# arXiv release preparation

This is a release candidate checklist, not a record of publication.

## Repository

- [x] Apache License, Version 2.0.
- [x] Jan Hubička as software citation author; Sofia Brenner and Jan Hubička
      as article authors in CITATION.cff.
- [x] Pinned Lean toolchain; no other Lake packages.
- [x] Formalization guide, explicit external dependency, and checked marker crosswalk.
- [x] Clean local source build, full visible-declaration axiom inventory
      (1,545 visible constants; 271 inaccessible generated constants reported
      separately), 295 named checks, source/import checks, 29 markers covering
      55 declarations, and 12 audit regression tests.
- [x] Independent kernel replay of all 37 project modules, including their
      private data parts, against their imported environments.
- [x] Complete the final strict audit including a fresh replay of the entire
      imported environment (including Lean's standard library); passed both
      locally and in GitHub Actions.
- [x] Prepare standalone wiki pages and publication instructions.
- [x] Make the repository publicly accessible with author approval.
- [x] Publish the [prepared wiki](https://github.com/janhubicka/lean-steiner-EPPA/wiki)
      and verify its rendered pages.
- [x] Verify a successful [exact-commit GitHub Actions run](https://github.com/janhubicka/lean-steiner-EPPA/actions/runs/52618877601)
      and retain the audit artifact attached to that run.
- [ ] Create the intended `arxiv-v1` tag/release only after author approval;
      use the actual manuscript arXiv identifier once assigned.

## Verified revision

The manuscript pins `46582f48d677edb51d9e9c0c5888d8ce1cef10d6`.
[GitHub Actions run 52618877601, attempt 2](https://github.com/janhubicka/lean-steiner-EPPA/actions/runs/52618877601), completed on 29 December 2026,
reported `STRICT RELEASE AUDIT PASSED` for exactly that revision. The audit
artifact contains the build, axiom inventory, named checks, per-module and
fresh-environment replay logs. Its artifact ID is 18191791490.
The independent local fresh kernel replay also passed. All subsequent
documentation-only edits preserve the audited Lean declarations.

## Manuscript

Keep Sofia's proofread text unchanged. The source is in the separate manuscript
repository. The authors have chosen to retain validation markers. The
acknowledgements TODO has been resolved, with the Czech Science Foundation
and DYNASNET grants recorded. Keep the working comments in the manuscript;
prepare a separate submission copy when authorized. The marker crosswalk can
be checked on the actual source before packaging, from a checkout of the
exact manuscript-pinned revision:

```sh
python3 scripts/check_release.py --inventory .lake/steiner-eppa-audit/project-axioms.log --manuscript /path/to/steiner-parity.tex --expected-revision "$(git rev-parse HEAD)"
```

The paper's arXiv submission and article license are separate from the
Apache-2.0 Lean software license.
