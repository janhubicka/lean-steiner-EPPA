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
lines = [line for line in audit.splitlines() if 'depends on axioms:' in line or 'does not depend on any axioms' in line]
assert len(lines) == 136, f'Expected 136 audited declarations, got {len(lines)}'
for line in lines:
    if 'depends on axioms:' in line:
        names = {x.strip() for x in line.split('[', 1)[1].split(']', 1)[0].split(',') if x.strip()}
        assert names <= allowed, f'Unexpected axioms {names - allowed}: {line}'
print('All 136 named declarations passed the axiom audit.')
PY
