#!/usr/bin/env python3
"""Check project graph, trusted-source hygiene, and the complete axiom inventory.

This complements Lean's build and fresh kernel replay. It is not a Lean parser.
"""
import argparse
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
MODULE = "SteinerEPPA"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN = re.compile(
    r"(?<![\w'])(?:sorryAx|sorry|admit|axiom|constant|opaque|unsafe|"
    r"implemented_by|extern|csimp|native_decide|ofReduceBool|ofReduceNat|"
    r"trustCompiler|skipKernelTC|elab|macro|syntax)(?![\w'])|"
    r"#exit\b|(?<![\w'])partial\s+def\b"
)

def lexical_code(source):
    """Mask nested comments, strings and chars without changing offsets."""
    out, i, depth = [], 0, 0
    in_string = False
    def mask(s):
        return "".join("\n" if c == "\n" else " " for c in s)
    while i < len(source):
        c, pair = source[i], source[i:i+2]
        if depth:
            if pair == "/-":
                depth += 1
                out.append("  "); i += 2
            elif pair == "-/":
                depth -= 1
                out.append("  "); i += 2
            else:
                out.append(mask(c)); i += 1
        elif in_string:
            if c == "\\" and i+1 < len(source):
                out.append(mask(source[i:i+2])); i += 2
            else:
                out.append(mask(c)); i += 1
                if c == '"':
                    in_string = False
        elif pair == "--":
            stop = source.find("\n", i)
            stop = len(source) if stop < 0 else stop
            out.append(mask(source[i:stop])); i = stop
        elif pair == "/-":
            depth = 1; out.append("  "); i += 2
        elif c == '"':
            in_string = True; out.append(" "); i += 1
        elif c == "'" and (i == 0 or not (source[i-1].isalnum() or source[i-1] in "_'")):
            literal = re.match(r"'(?:\\.|[^'\\\n])'", source[i:])
            if literal:
                out.append(mask(literal[0])); i += len(literal[0])
            else:
                out.append(c); i += 1
        else:
            out.append(c); i += 1
    if depth or in_string:
        raise ValueError("Unterminated comment or string")
    return "".join(out)

def module_files():
    files = [ROOT / (MODULE + ".lean"), *sorted((ROOT / MODULE).rglob("*.lean"))]
    return {".".join(p.relative_to(ROOT).with_suffix("").parts): p for p in files}

def check_sources():
    files = module_files()
    graph = {}
    for module, path in files.items():
        code = lexical_code(path.read_text(encoding="utf-8"))
        banned = list(FORBIDDEN.finditer(code))
        if banned:
            raise ValueError(f"{path}: forbidden source construct(s): " +
                ", ".join(f"{code.count(chr(10), 0, m.start())+1}:{m[0]}" for m in banned))
        imports = re.findall(r"^\s*(?:public\s+)?import\s+([\w.]+)\s*$", code, re.M)
        graph[module] = [i for i in imports if i == MODULE or i.startswith(MODULE+".")]
        for imp in graph[module]:
            if imp not in files:
                raise ValueError(f"{module} imports missing project module {imp}")
    seen, pending = set(), [MODULE]
    while pending:
        mod = pending.pop()
        if mod not in seen:
            seen.add(mod)
            pending.extend(graph[mod])
    if seen != set(files):
        raise ValueError(f"Unreachable modules: {set(files)-seen}")
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    if manifest["packages"]:
        raise ValueError("Unexpected external Lake dependencies")
    print(f"PASS: source hygiene and import closure ({len(files)} production modules, no Lake dependencies)")

def read_inventory(path):
    checked, unavailable, summary = {}, {}, None
    for line in path.read_text().splitlines():
        bits = line.split("\t")
        kind = bits[0]
        if kind == "PROJECT_AXIOMS":
            _, module, decl, deps = bits
            if decl in checked or decl in unavailable:
                raise ValueError(f"Duplicate declaration {decl}")
            axioms = set(filter(None, deps.split(",")))
            if axioms - ALLOWED:
                raise ValueError(f"Unexpected axiom(s) {axioms-ALLOWED} in {decl}")
            checked[decl] = module
        elif kind == "PROJECT_UNAVAILABLE":
            _, module, decl = bits
            if decl in checked or decl in unavailable:
                raise ValueError(f"Duplicate declaration {decl}")
            unavailable[decl] = module
        elif kind == "PROJECT_AXIOMS_DONE":
            if summary is not None:
                raise ValueError("Duplicate inventory summary")
            summary = tuple(map(int, bits[1:]))
        elif line.strip():
            raise ValueError(f"Unexpected inventory output: {line[:200]}")
    if not checked or summary != (len(checked), len(unavailable), len(checked)+len(unavailable)):
        raise ValueError(f"Incomplete inventory: {summary}")
    modules = set(checked.values()) | set(unavailable.values())
    expected = set(module_files()) - {MODULE} # root is import-only
    if modules != expected:
        raise ValueError(f"Module coverage mismatch: missing {expected-modules}, extra {modules-expected}")
    print(f"PASS: {len(checked)} visible project-owned declarations; "
          f"{len(unavailable)} inaccessible declarations; {len(modules)} declaring modules")
    return checked

def check_crosswalk(checked):
    crosswalk = json.loads((ROOT / "docs/manuscript-markers.json").read_text())
    names = set()
    for entry in crosswalk["markers"]:
        path = ROOT / entry["file"]
        line = path.read_text().splitlines()[entry["line"]-1]
        local_name = entry["anchor"].rsplit(".", 1)[-1]
        if not re.match(r"^(?:theorem|lemma|def|noncomputable def)\s+"+re.escape(local_name)+r"\b", line):
            raise ValueError(f"Stale marker line: {entry['file']}:{entry['line']} ({entry['anchor']})")
        expected_module = ".".join(path.relative_to(ROOT).with_suffix("").parts)
        if checked.get(entry["anchor"]) != expected_module:
            raise ValueError(f"Anchor {entry['anchor']} missing or in wrong module")
        if entry["anchor"] not in entry["declarations"]:
            raise ValueError(f"Anchor not listed as a checked declaration: {entry['anchor']}")
        for name in entry["declarations"]:
            if name not in checked:
                raise ValueError(f"Manuscript-linked declaration not audited: {name}")
            names.add(name)
        if entry["status"] not in {"verified", "relative"}:
            raise ValueError(f"Unknown marker status: {entry['status']}")
        if (entry["status"] == "relative") != ("external_hypothesis" in entry):
            raise ValueError(f"Incorrect external-hypothesis metadata: {entry['anchor']}")
        if entry.get("external_hypothesis") and entry["external_hypothesis"] not in checked:
            raise ValueError("External hypothesis absent from checked interface declarations")
    print(f"PASS: {len(crosswalk['markers'])} manuscript markers covering {len(names)} distinct declarations")

def check_manuscript(path, expected_revision=None):
    """Check the separately maintained TeX source when it is available."""
    crosswalk = json.loads((ROOT / "docs/manuscript-markers.json").read_text())
    source = path.read_text()
    repositories = re.findall(r"^\\newcommand\{\\leanrepo\}\{([^}]+)\}\s*$", source, re.M)
    if repositories != ["https://github.com/janhubicka/lean-steiner-EPPA"]:
        raise ValueError("Unexpected or ambiguous manuscript repository")
    revisions = re.findall(r"^\\newcommand\{\\leancommit\}\{([^}]+)\}\s*$", source, re.M)
    if len(revisions) != 1 or not re.fullmatch(r"[0-9a-f]{40}", revisions[0]):
        raise ValueError("Manuscript must pin one full Git commit SHA")
    if expected_revision is not None and revisions[0] != expected_revision:
        raise ValueError(f"Manuscript pins {revisions[0]}, not {expected_revision}")
    actual = []
    pattern = re.compile(r"\\lean(verified|interface|partial)at\{([^}]+)\}\{(\d+)\}\{([^}]+)\}")
    for lineno, line in enumerate(source.splitlines(), 1):
        for match in pattern.finditer(line):
            status, file, anchor_line, label = match.groups()
            actual.append((lineno, "relative" if status == "interface" else status,
                           file, int(anchor_line), label))
    expected = [(m["manuscript_line"], m["status"], m["file"], m["line"], m["label"])
                for m in crosswalk["markers"]]
    if actual != expected:
        raise ValueError("The manuscript's validation marker anchors, labels or statuses differ from the checked crosswalk")
    print(f"PASS: actual TeX source matches all {len(expected)} marker anchors, labels and statuses; pin {revisions[0]}")

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--inventory", type=Path)
    parser.add_argument("--manuscript", type=Path)
    parser.add_argument("--expected-revision", help="Full Lean Git commit SHA expected in the TeX source")
    args = parser.parse_args()
    if args.expected_revision and not args.manuscript:
        parser.error("--expected-revision requires --manuscript")
    check_sources()
    if args.inventory:
        check_crosswalk(read_inventory(args.inventory))
    if args.manuscript:
        check_manuscript(args.manuscript, args.expected_revision)

if __name__ == "__main__":
    main()
