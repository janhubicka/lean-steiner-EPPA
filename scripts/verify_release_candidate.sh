#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
# Do not trust the root project cache; check the current source revision.
lake clean
mkdir -p .lake/steiner-eppa-audit
lake build 2>&1 | tee .lake/steiner-eppa-audit/build.log
lake env lean scripts/Audit.lean 2>&1 | tee .lake/steiner-eppa-audit/axioms.log
python3 - <<'PY'
from pathlib import Path
import re
build = Path('.lake/steiner-eppa-audit/build.log').read_text()
audit = Path('.lake/steiner-eppa-audit/axioms.log').read_text()
assert not re.search(r'\bwarning:', build, re.I), 'Build warning'
assert 'sorryAx' not in audit, 'Unproved declaration in the audit'
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
# Lean may wrap a long list of axioms over several lines.
checks = re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)\s*$", audit, re.M)
assert len(checks) == 226, f'Expected 226 audited declarations, got {len(checks)}'
for name, axioms in checks:
    names = {x.strip() for x in axioms.split(',') if x.strip()}
    assert names <= allowed, f'Unexpected axioms {names - allowed}: {name}'
print('All 226 named declarations passed the axiom audit.')
PY
