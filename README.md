# lean-steiner-EPPA

Lean 4 formalization accompanying Sofia Brenner and Jan Hubička's
[*Coherent EPPA for partial and complete Steiner triple systems*](https://github.com/janhubicka/Otto-simplified/blob/main/steiner-parity.tex).

**[Mathematical guide and validation scope](docs/FORMALIZATION.md)** ·
[Manuscript-marker crosswalk](docs/manuscript-markers.json) ·
[Public wiki](https://github.com/janhubicka/lean-steiner-EPPA/wiki) ·
[Software citation](CITATION.cff) · [Release checklist](docs/RELEASE_CHECKLIST.md)

The two qualitative coherent EPPA theorems are kernel-checked without
external mathematical assumptions. The exact valuation-witness size and the
smaller complete witness are also checked. The all-admissible-orders result
uses Doyen–Wilson's classical subsystem-existence theorem as an explicit
hypothesis; Cameron's equivariant construction and order arithmetic are proved
in Lean.

## Main statements

| Manuscript result | Lean declaration |
| --- | --- |
| Coherent EPPA for finite uniform hypergraphs, exact edge count and independence of totalisation | `SteinerEPPA.Parity.ordinary_uniform_coherent_eppa_with_size` |
| Coherent EPPA for finite partial Steiner triple systems | `SteinerEPPA.System.coherent_eppa` |
| Canonical partial witness, including exact size | `SteinerEPPA.System.canonical_partial_witness_with_size` |
| Coherent EPPA for finite complete Steiner triple systems | `SteinerEPPA.Cameron.complete_coherent_eppa` |
| Explicit integer size bounds | `SteinerEPPA.System.canonical_ordinary_bound`, `canonical_ordinary_complete_bound`, `canonical_readable_complete_order` |
| Complete witness of order less than N⁴ | `SteinerEPPA.System.canonical_smaller_complete_order` |
| All admissible orders w > 6N⁸ (relative to Doyen–Wilson) | `SteinerEPPA.System.canonical_complete_sizes_of_DoyenWilson` |

## Reproduce the verification

The pinned Lean toolchain is recorded in `lean-toolchain`. The development
uses Lean's core and `Std`, with no third-party Lake dependencies.

```sh
lake build
bash scripts/verify_release_candidate.sh
```

The strict gate requires a clean tracked checkout. For an explicitly local
development snapshot, use `bash scripts/verify_release_candidate.sh --worktree`.
It performs a clean build, source and import-graph checks, a complete inventory
of visible project-owned constants, the named theorem audits, a check of the
manuscript-marker crosswalk, regression tests and fresh kernel replay. The
audit logs are written to `.lake/steiner-eppa-audit/`. Only
`propext`, `Classical.choice`, and `Quot.sound` are permitted in audited
transitive proof dependencies. Inaccessible generated declarations are
reported separately.

For the current release candidate, the clean local build, 1,545 visible
project constants, 295 named checks, 29 manuscript markers (55 distinct
declarations), 12 regression tests, and replay of all 37 project modules
passed. The 271 inaccessible generated constants are reported separately.
The complete fresh replay passed both locally and in [GitHub Actions](https://github.com/janhubicka/lean-steiner-EPPA/actions/runs/52618877601)
for the manuscript's pinned revision `46582f48d677edb51d9e9c0c5888d8ce1cef10d6`.
See the [release checklist](docs/RELEASE_CHECKLIST.md) for the audit record.

## AI disclosure and citation

The Lean formalization was carried out by **Jan Hubička** using **OpenAI
ChatGPT 6.2 Sol**. The assistant contributed to mathematical representations,
definitions and Lean proofs, auxiliary results, verification scripts and
documentation. Lean's kernel checks the resulting declarations. The article
has its own AI-assistance statement; this disclosure concerns the Lean
development.

The software citation author is Jan Hubička; the article's authors are Sofia
Brenner and Jan Hubička, recorded separately in [CITATION.cff](CITATION.cff).
Please cite the exact source revision. The intended versioned release is
`arxiv-v1`; a versioned release is not implied by this development snapshot.

## License

[Apache License, Version 2.0](LICENSE).
This license applies to the Lean software repository, not to the separate
article or its eventual arXiv license.
