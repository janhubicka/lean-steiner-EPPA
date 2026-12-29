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
- [ ] Complete the final strict audit including a fresh replay of the entire
      imported environment (including Lean's standard library).
- [x] Prepare standalone wiki pages and publication instructions.
- [ ] Make the repository publicly accessible if approved by the author.
- [ ] Publish the prepared wiki after public access is enabled.
- [ ] Verify a successful exact-commit GitHub Actions run and archive its logs.
- [ ] Create the intended `arxiv-v1` tag/release only after author approval;
      use the actual manuscript arXiv identifier once assigned.

The current working-repository CI runs have failed before any recorded build
step; they are not evidence of a Lean proof failure. Local audit evidence is
recorded independently. Do not describe the release as CI-verified until the
exact revision has passed.

## Manuscript

Keep Sofia's proofread text unchanged. The source is in the separate manuscript
repository. The unobtrusive margin links remain the working-draft default;
to generate a review-free PDF after resolving the author-only acknowledgement
TODO, compile with the existing `SteinerPlain` switch:

```sh
pdflatex -interaction=nonstopmode -halt-on-error -jobname=steiner-parity '\def\SteinerPlain{}\input{steiner-parity.tex}'
pdflatex -interaction=nonstopmode -halt-on-error -jobname=steiner-parity '\def\SteinerPlain{}\input{steiner-parity.tex}'
```

For direct arXiv compilation without command-line macros, the submission copy
can select `\ValidationMarkersOff` in the preamble. The marker crosswalk can
be checked on the actual source before packaging:

```sh
python3 scripts/check_release.py --inventory .lake/steiner-eppa-audit/project-axioms.log --manuscript /path/to/steiner-parity.tex --expected-revision "$(git rev-parse HEAD)"
```

The paper's arXiv submission and article license are separate from the
Apache-2.0 Lean software license.
