import json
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

class ManuscriptTests(unittest.TestCase):
    revision = "a" * 40
    source = (
        r"\newcommand{\leanrepo}{https://github.com/janhubicka/lean-steiner-EPPA}" "\n"
        r"\newcommand{\leancommit}{" + revision + "}\n"
        r"\leaninterfaceat{SteinerEPPA/A.lean}{5}{A.theorem (relative)}" "\n"
    )

    def check(self, source, expected_revision=None):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "docs").mkdir()
            (root / "docs/manuscript-markers.json").write_text(json.dumps({"markers": [{
                "manuscript_line": 3, "status": "relative", "file": "SteinerEPPA/A.lean",
                "line": 5, "label": "A.theorem (relative)"}]}))
            path = root / "paper.tex"
            path.write_text(source)
            with patch.object(audit, "ROOT", root):
                audit.check_manuscript(path, expected_revision)

    def test_exact_marker_and_pin(self):
        self.check(self.source, self.revision)

    def test_stale_pin(self):
        with self.assertRaises(ValueError):
            self.check(self.source, "b" * 40)

    def test_wrong_repository(self):
        with self.assertRaises(ValueError):
            self.check(self.source.replace("lean-steiner-EPPA", "other"))

    def test_wrong_status(self):
        with self.assertRaises(ValueError):
            self.check(self.source.replace("leaninterfaceat", "leanverifiedat"))

    def test_wrong_label(self):
        with self.assertRaises(ValueError):
            self.check(self.source.replace("A.theorem (relative)", "A.theorem"))

if __name__ == "__main__":
    unittest.main()
