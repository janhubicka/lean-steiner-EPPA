# Reproducing the verification

## Build a pinned revision

Install Lean via elan, clone the software repository, and check out the
revision cited by the manuscript or the release you are verifying.

```sh
git clone https://github.com/janhubicka/lean-steiner-EPPA.git
cd lean-steiner-EPPA
git checkout <revision>
lake build
```

The required Lean version is recorded in `lean-toolchain`. There are no
third-party Lake packages. No external mathematical axiom is added.

## Release audit

Run the strict gate from a clean Git checkout:

```sh
bash scripts/verify_release_candidate.sh
```

Use `--worktree` only for local development or a source archive: it does
not certify a clean revision. Logs are written to
`.lake/steiner-eppa-audit/`. The gate requires a warning-free clean build,
source and import-graph checks, regression tests, an inventory of visible
project constants using Lean's transitive axiom collector, named endpoint
checks, marker crosswalk checks, per-module kernel replay including private
data, and a fresh replay of the entire imported environment. Only the
standard axioms `propext`, `Classical.choice`, and `Quot.sound` are permitted
in the checked transitive dependencies.

Inaccessible generated names are explicitly reported rather than counted as
directly audited. The axiom audit is not a claim that every manuscript sentence
has a separate theorem. The current [release checklist](https://github.com/janhubicka/lean-steiner-EPPA/blob/main/docs/RELEASE_CHECKLIST.md)
records the completed checks. The manuscript's pinned revision
`46582f48d677edb51d9e9c0c5888d8ce1cef10d6` passed the entire
strict gate in [GitHub Actions](https://github.com/janhubicka/lean-steiner-EPPA/actions/runs/52618877601), including the fresh replay of all
imported constants. A separate local fresh replay passed as well.
Do not infer a passed strict release audit from a passed build alone.

## Check the actual manuscript

The source is maintained separately. With the matching TeX file on disk,
run the following from the checked-out Lean revision after an inventory
has been generated:

```sh
python3 scripts/check_release.py \
  --inventory .lake/steiner-eppa-audit/project-axioms.log \
  --manuscript /path/to/steiner-parity.tex \
  --expected-revision "$(git rev-parse HEAD)"
```

The check compares each anchor, label and verification status against the
reviewed crosswalk, checks the repository and exact revision pin, checks
the actual declaration at the anchor line, and verifies all the named
companion declarations against the axiom inventory.

The [machine-readable crosswalk](https://github.com/janhubicka/lean-steiner-EPPA/blob/main/docs/manuscript-markers.json)
is maintained with the formalization. See [Validation markers](Validation-markers)
for a readable index.
