# lean-steiner-EPPA

Lean 4 validation accompanying Sofia Brenner and Jan Hubička's *Coherent EPPA for partial and complete Steiner triple systems* ([manuscript](https://github.com/janhubicka/Otto-simplified/blob/main/steiner-parity.tex)).

The repository follows `lean-BANANA`: the same pinned Lean toolchain, a root library importing the production modules, a clean strict CI build, named axiom auditing, and manuscript markers tied to a source revision and declaration. The development uses only Lean's `Std`; no Mathlib or unrelated theorem dependencies are required. **The main coherent EPPA theorem for finite partial Steiner triple systems is kernel-checked**, including a closed induced embedding, finiteness of the witness, automorphism extensions and coherence.

## Checked statements

| Manuscript step | Lean declaration |
| --- | --- |
| Section 2: qualitative coherent EPPA for finite uniform hypergraphs | `SteinerEPPA.Parity.ordinary_uniform_coherent_eppa` (`UniformEPPA.lean`), including finiteness, uniformity, induced base, automorphism, extension and coherence; exact size formula pending |
| Section 2: ordered complement matching and valuation symmetry | `Matching.extendPermutation_comp` (`Matching.lean`), `Parity.edgeParity_flip` (`Parity.lean`), `Parity.edgeParity_relabel` (`Relabel.lean`) |
| Section 3: finite balanced closed-set list and equal positive support sizes | `System.exists_balanced_closed_list`, `closedList_intersection`, `supportCount_eq`, `supportCount_pos` (`FiniteSets.lean`) |
| Section 3: trace containment counts and descending-rank subtraction | `System.trace_upper_counts`, `trace_exact_counts` (`TraceCounts.lean`) |
| Section 3: equality of transported exact trace-class sizes | `System.PartialAuto.trace_class_count` (`TraceTransport.lean`) |
| Section 3: fixed-number matching and coherence | `System.PartialAuto.traceMatch_comp`, `traceMatch_inverse` (`TraceMatching.lean`), `supportMap_comp`, `supportMap_partialIso` (`SupportMatching.lean`) |
| Main theorem: finite closed induced witness with coherent automorphism extensions | `System.coherent_eppa` (`SteinerWitness.lean`); includes the empty case, independence of totalisation of partial maps, and no completion hypothesis |
| Section 4: deduction of complete coherent EPPA from Cameron's equivariant completion | `System.complete_coherent_eppa_of_completion` (`Completion.lean`); external completion theorem is an explicit hypothesis, not a custom axiom |
| Section 2: cancellation in the coherence calculation | `SteinerEPPA.conjugated_composition` (`SteinerEPPA/Coherence.lean`); assumes coherence of the underlying permutations and the flip involution |
| Section 3: three-cover test defines a partial Steiner triple system | `SteinerEPPA.FamilyPoint.system`, `edge_unique` (`SteinerEPPA/Family.lean`) |
| Section 3, equation (2): support inclusion iff closure | `SteinerEPPA.System.support_subset_iff_closure` (`SteinerEPPA/Supports.lean`), assuming closedness and intersection representation |
| Supports nonempty and injective | `SteinerEPPA.System.support_nonempty`, `support_injective` (`Supports.lean`) |
| Closure of a pair consists of the pair and its possible third point | `SteinerEPPA.System.closure_pair` (`Basic.lean`) |
| Induced-family hypothesis gives the pair-trace condition | `SteinerEPPA.System.pairTrace_of_induced` (`Family.lean`) |
| Verification: pair coverage, edge preservation/reflection, and closed image | `SteinerEPPA.System.covered_pair_iff`, `supportPoint_edge_iff`, `supportPoint_image_closed` (`Family.lean`) |

## Representation and scope

A partial Steiner system is represented by a symmetric ternary relation on distinct vertices with unique third points. Sets are predicates, and support families are predicates on predicates. Finiteness is witnessed by an exhaustive list of vertices. The descending-rank maximum-plus-one algorithm produces an actual finite list of closed sets, with equal upper counts for closed sets of equal cardinality and with every closed set appearing. The ordinary uniform hypergraph construction uses the finite family of k-subsets, incidence-restricted Boolean valuations, and coherent permutations obtained by fixed-number matching of complements.

The actual balanced closed-set list is used in the ordinary parity valuation construction. The induced-base condition and the closed embedding into the three-cover family are proved, not assumed. Trace-class matching is by fixed numbers, with the full-domain trace class discarded when restricting to the union of supports. The top-level theorem `System.coherent_eppa` has only finite enumeration as a hypothesis. The complete-system corollary is checked relative to the equivariant completion interface; the existence in Cameron's construction is not yet formalised. The exact ordinary cardinality formula, the quantitative bounds on the list and the smaller complete witness, and the switch construction remain to be checked.

## Reproduction

```
bash scripts/verify_release_candidate.sh
```

This cleans the local Lake build, builds all production modules, checks warnings, prints the axioms of the 82 named declarations and checks that only Lean's standard classical axioms occur. The exact-head CI workflow uploads build and axiom logs. Repository code contains no `sorry` or custom axioms.

The Lean development uses ChatGPT 6.2 Sol with Jan Hubička. The manuscript's AI statement is separate; kernel checking does not by itself establish the correspondence of every mathematical statement in the manuscript.
