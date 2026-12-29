import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch
import check_release as audit

class SourceHygieneTests(unittest.TestCase):
    def test_mask_comments_and_literals(self):
        src = 'def a := "sorry" -- admit\n/- outer /- axiom -/ macro -/\n theorem t := sorry'
        code = audit.lexical_code(src)
        self.assertEqual(len(src), len(code))
        self.assertEqual(code.count("\n"), src.count("\n"))
        self.assertEqual([m[0] for m in audit.FORBIDDEN.finditer(code)], ["sorry"])

    def test_malformed_comment(self):
        with self.assertRaises(ValueError):
            audit.lexical_code("/- unclosed")

    def test_chars_and_prime_names(self):
        src = "def f' := 'a'"
        self.assertIn("f'", audit.lexical_code(src))

class InventoryTests(unittest.TestCase):
    def parse(self, lines):
        with tempfile.TemporaryDirectory() as directory:
            p = Path(directory) / "inventory"
            p.write_text(lines)
            with patch.object(audit, "module_files", return_value={"SteinerEPPA": None, "SteinerEPPA.A": None}):
                return audit.read_inventory(p)

    def test_valid(self):
        self.assertEqual(self.parse(
            "PROJECT_AXIOMS\tSteinerEPPA.A\tSteinerEPPA.a\tpropext\n"
            "PROJECT_UNAVAILABLE\tSteinerEPPA.A\tprivate.a\n"
            "PROJECT_AXIOMS_DONE\t1\t1\t2\n"),
            {"SteinerEPPA.a": "SteinerEPPA.A"})

    def test_forbidden_axiom(self):
        with self.assertRaises(ValueError):
            self.parse("PROJECT_AXIOMS\tSteinerEPPA.A\ta\tsorryAx\nPROJECT_AXIOMS_DONE\t1\t0\t1\n")

    def test_truncated_summary(self):
        with self.assertRaises(ValueError):
            self.parse("PROJECT_AXIOMS\tSteinerEPPA.A\ta\t\n")

    def test_duplicate(self):
        with self.assertRaises(ValueError):
            self.parse("PROJECT_AXIOMS\tSteinerEPPA.A\ta\t\nPROJECT_UNAVAILABLE\tSteinerEPPA.A\ta\nPROJECT_AXIOMS_DONE\t1\t1\t2\n")

if __name__ == "__main__":
    unittest.main()
