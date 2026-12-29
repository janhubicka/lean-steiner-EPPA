# lean-steiner-EPPA

Lean 4 validation accompanying Sofia Brenner and Jan Hubička's *Coherent EPPA for partial and complete Steiner triple systems* ([manuscript](https://github.com/janhubicka/Otto-simplified/blob/main/steiner-parity.tex)).

The repository follows `lean-BANANA`: the same pinned Lean toolchain, a root library importing the production modules, a clean strict CI build, named axiom auditing, and manuscript markers tied to a source revision and declaration. The initial development uses only Lean's `Std`; no Mathlib or unrelated theorem dependencies are required for these steps. The scope of the initial validation is limited to the results below (the main EPPA theorem is **not yet validated**).

## Checked statements

| Manuscript step | Lean declaration |
| --- | --- |
| Section 2: cancellation in the coherence calculation | `SteinerEPPA.conjugated_composition` (`SteinerEPPA/Coherence.lean`); assumes coherence of the underlying permutations and the flip involution |
| Section 3: three-cover test defines a partial Steiner triple system | `SteinerEPPA.FamilyPoint.system`, `edge_unique` (`SteinerEPPA/Family.lean`) |
| Section 3, equation (2): support inclusion iff closure | `SteinerEPPA.System.support_subset_iff_closure` (`SteinerEPPA/Supports.lean`), assuming closedness and intersection representation |
| Supports nonempty and injective | `SteinerEPPA.System.support_nonempty`, `support_injective` (`Supports.lean`) |
| Closure of a pair consists of the pair and its possible third point | `SteinerEPPA.System.closure_pair` (`Basic.lean`) |
| Induced-family hypothesis gives the pair-trace condition | `SteinerEPPA.System.pairTrace_of_induced` (`Family.lean`) |
| Verification: pair coverage, edge preservation/reflection, and closed image | `SteinerEPPA.System.covered_pair_iff`, `supportPoint_edge_iff`, `supportPoint_image_closed` (`Family.lean`) |

## Representation and scope

A partial Steiner system is represented by a symmetric ternary relation on distinct vertices with unique third points. Sets are predicates, and support families are predicates on predicates. The lemmas hold without finiteness. The list is an indexed family of closed sets, whose intersection representation is a hypothesis; its existence and equal-count construction are not yet proved. The ordinary uniform hypergraph valuation witness, its parity-preserving permutation extensions, trace matching, bounds, Cameron completion and the small complete witness remain to be formalised. No claim is made yet that the paper's main theorem or bounds have been kernel-checked.

## Reproduction

```
bash scripts/verify_release_candidate.sh
```

This cleans the local Lake build, builds all production modules, checks warnings, prints the axioms of the 12 manuscript-linked declarations and checks that only Lean's standard classical axioms occur. The exact-head CI workflow uploads build and axiom logs. Repository code contains no `sorry` or custom axioms.

The Lean development uses ChatGPT 6.2 Sol with Jan Hubička. The manuscript's AI statement is separate; kernel checking does not by itself establish the correspondence of every mathematical statement in the manuscript.
