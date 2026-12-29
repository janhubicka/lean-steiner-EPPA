#!/usr/bin/env bash
# Strict audit for a clean tracked snapshot; --worktree explicitly permits
# a development checkout (including source archives without Git metadata).
set -euo pipefail
cd "$(dirname "$0")/.."
worktree=false
if [[ "${1:-}" = --worktree ]]; then
  worktree=true
  shift
fi
test "$#" -eq 0
if ! command -v lake >/dev/null 2>&1; then
  echo "Lean Lake is required; use the pinned lean-toolchain" >&2
  exit 2
fi
if ! $worktree; then
  test "$(git rev-parse --show-toplevel)" = "$PWD"
  git diff --exit-code HEAD --
  test -z "$(git ls-files --others --exclude-standard)"
  head=$(git rev-parse HEAD)
else
  head=worktree
fi
export PYTHONDONTWRITEBYTECODE=1
logdir=".lake/steiner-eppa-audit"
lake clean
mkdir -p "$logdir"
{
  echo "Source snapshot: $head"
  cat lean-toolchain
  lake env lean --version
  sha256sum lean-toolchain lakefile.toml lake-manifest.json
  python3 scripts/check_release.py
  python3 -m unittest discover -s scripts -p 'test_*.py'
  lake build 2>&1 | tee "$logdir/build.log"
  lake env lean scripts/CheckAllProjectAxioms.lean >"$logdir/project-axioms.log" 2>&1
  python3 scripts/check_release.py --inventory "$logdir/project-axioms.log"
  lake env lean scripts/Audit.lean 2>&1 | tee "$logdir/axioms.log"
  python3 - <<'PY'
from pathlib import Path
import re
build = Path('.lake/steiner-eppa-audit/build.log').read_text()
audit = Path('.lake/steiner-eppa-audit/axioms.log').read_text()
assert not re.search(r'\bwarning:', build, re.I), 'Build warning'
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
checks = re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)\s*$", audit, re.M)
expected = re.findall(r'^#print axioms (\S+)$', Path('scripts/Audit.lean').read_text(), re.M)
assert len(checks) == len(expected) and set(n for n, _ in checks) == set(expected), 'Missing or duplicate named audit records'
for name, axioms in checks:
    names = {x.strip() for x in axioms.split(',') if x.strip()}
    assert names <= allowed, f'Unexpected axioms {names - allowed}: {name}'
print(f'All {len(checks)} named declarations passed the axiom audit.')
PY
  # The independent kernel replay is part of the release gate, not a claim
  # about the direct accessibility of every private compiler-generated name.
  # Every project module, including its private constants, is replayed.
  mapfile -t modules < <(sed -n 's/^import \(SteinerEPPA[^ ]*\)$/\1/p' SteinerEPPA.lean)
  modules+=(SteinerEPPA)
  lake env lean --run scripts/ReplayKernel.lean "${modules[@]}" 2>&1 | tee "$logdir/project-replay.log"
  lake env lean --run scripts/ReplayKernel.lean --fresh 2>&1 | tee "$logdir/kernel-replay.log"
  if ! $worktree; then
    git diff --exit-code HEAD --
    test "$(git rev-parse HEAD)" = "$head"
  fi
  echo "STRICT RELEASE AUDIT PASSED: $head"
} 2>&1 | tee "$logdir/verification.log"
