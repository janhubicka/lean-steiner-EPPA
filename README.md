# lean-steiner-EPPA

Lean 4 validation accompanying Sofia Brenner and Jan Hubička's *Coherent EPPA for partial and complete Steiner triple systems* ([manuscript](https://github.com/janhubicka/Otto-simplified/blob/main/steiner-parity.tex)).

The repository follows `lean-BANANA`: the same pinned Lean toolchain, a root library importing the production modules, a clean strict CI build, named axiom auditing, and manuscript markers tied to a source revision and declaration. The development uses only Lean's `Std`; no Mathlib or unrelated theorem dependencies are required. **Both qualitative coherent EPPA theorems, for finite partial and complete Steiner triple systems, are kernel-checked**, including closed induced embeddings, finiteness of the witnesses, automorphism extensions and coherence.

## Checked statements

| Manuscript step | Lean declaration |
| --- | --- |
| Section 2: coherent EPPA and exact edge count for finite uniform hypergraphs | `SteinerEPPA.Parity.ordinary_uniform_coherent_eppa` (`UniformEPPA.lean`), including finiteness, uniformity, induced base, automorphism, extension and coherence; `ordinary_uniform_coherent_eppa_with_size` (`ValuationCount.lean`) also identifies the exact number of hyperedges |
| Section 2: ordered complement matching and valuation symmetry | `Matching.extendPermutation_comp` (`Matching.lean`), `Parity.edgeParity_flip` (`Parity.lean`), `Parity.edgeParity_relabel` (`Relabel.lean`) |
| Section 3: finite balanced closed-set list and equal positive support sizes | `System.exists_balanced_closed_list`, `closedList_intersection`, `supportCount_eq`, `supportCount_pos` (`FiniteSets.lean`) |
| Section 3: trace containment counts and descending-rank subtraction | `System.trace_upper_counts`, `trace_exact_counts` (`TraceCounts.lean`) |
| Section 3: equality of transported exact trace-class sizes | `System.PartialAuto.trace_class_count` (`TraceTransport.lean`) |
| Section 3: fixed-number matching and coherence | `System.PartialAuto.traceMatch_comp`, `traceMatch_inverse` (`TraceMatching.lean`), `supportMap_comp`, `supportMap_partialIso` (`SupportMatching.lean`) |
| Main theorem: finite closed induced witness with coherent automorphism extensions | `System.coherent_eppa` (`SteinerWitness.lean`); includes the empty case, independence of totalisation of partial maps, and no completion hypothesis |
| Section 4: deduction of complete coherent EPPA from Cameron's equivariant completion | `System.complete_coherent_eppa_of_completion` (`Completion.lean`) |
| Section 4: Cameron's actual equivariant completion, and complete coherent EPPA | `Cameron.equivariant_completion`, `Cameron.complete_coherent_eppa` (`Cameron.lean`); no external completion hypothesis |
| Section 5: Pasch trade and simultaneous compatible switching | `Pasch.pair_coverage`, `Pasch.switch_complete` (`Pasch.lean`); abstract reusable switching lemma |
| Closed subsystem size gap in a complete system | `System.closed_growth` (`Bounds.lean`) |
| Section 3: general factorial recurrence bound and sharper complete-system list bound | `System.balancedList_factorial_bound`, `System.balancedList_complete_bound` (`ListBounds.lean`); the sharper bound is denominator-cleared with the exact binomial exponent |
| Section 5: incidence estimate, minimal list size, and majority support size | `System.balancedList_incidence_sum`, `balancedList_full_count`, `balancedList_min_length`, `balancedList_support_majority`, `balancedList_support_lt_length` (`WitnessBounds.lean`) |
| Section 5: union tags and the incidence-restricted binary encoding | `FamilyPoint.tripleUnion_pair_member`, `Parity.tripleUnion_fibreSimple`, `encode_injective_fibreSimple`, `triple_tag_identifies`, `triple_tag_ne_empty` (`UnionTags.lean`) |
| Section 5: actual linear lift of the ordinary extensions | `Parity.codeExtension_add`, `codeExtension_encode`, `codeExtension_inverse`, `codeExtension_empty`, `uniformCodeExtension_coherent` (`CodeAction.lean`) |
| Section 3: closed factorial sum and readable integer list bounds | `SizeArithmetic.balancedList_factorial_sum_bound`, `balancedList_factorial_readable`, `balancedList_complete_readable` (`SizeArithmetic.lean`) |
| Sections 3 and 5: arithmetic consequences of the ordinary size formula | `SizeArithmetic.ordinary_formula_bound_factorial`, `ordinary_formula_bound_complete`, `smaller_formula_bound` (`SizeArithmetic.lean`); `canonical_ordinary_bound` and `canonical_ordinary_complete_bound` (`ValuationCount.lean`) identify the actual canonical-witness integer bounds |
| Section 5: product fibre interchanges, all four old Pasch triples, simultaneous switches | `FibreProduct.interchanges_complete` (`FibreProduct.lean`), `TaggedProduct.Data.outer_edge`, `inner_edge` (`TaggedProduct.lean`), `blocks_compatible`, `completed_induced` (`TaggedPasch.lean`) |
| Section 5: equivariance and actual smaller complete coherent witness | `TaggedProduct.Data.Action.completedAuto_on` (`TaggedAction.lean`), `Parity.familyAction`, `System.Prepared.smaller_witness` (`SmallCompletion.lean`); the actual valuation extension acts on both coordinates |
| Section 5: all admissible larger orders | `System.canonical_all_large_orders`, `canonical_readable_large_orders` (`AdmissibleOrders.lean`), relative to the explicit Cameron large-orders theorem |
| Sections 2 and 5: exact binomial candidate counts, actual product order bound | `Parity.candidateEnum_length`, `candidateEnum_incident_count`, `System.Prepared.smallSystem_binomial_order_bound`, `smallSystem_formula_order_bound` (`Cardinality.lean`); `canonical_smaller_witness_cardinality` (`ValuationCount.lean`) compares the actual enumerated cardinalities |
| Section 2: cancellation in the coherence calculation | `SteinerEPPA.conjugated_composition` (`SteinerEPPA/Coherence.lean`); assumes coherence of the underlying permutations and the flip involution |
| Section 3: three-cover test defines a partial Steiner triple system | `SteinerEPPA.FamilyPoint.system`, `edge_unique` (`SteinerEPPA/Family.lean`) |
| Section 3, equation (2): support inclusion iff closure | `SteinerEPPA.System.support_subset_iff_closure` (`SteinerEPPA/Supports.lean`), assuming closedness and intersection representation |
| Supports nonempty and injective | `SteinerEPPA.System.support_nonempty`, `support_injective` (`Supports.lean`) |
| Closure of a pair consists of the pair and its possible third point | `SteinerEPPA.System.closure_pair` (`Basic.lean`) |
| Induced-family hypothesis gives the pair-trace condition | `SteinerEPPA.System.pairTrace_of_induced` (`Family.lean`) |
| Verification: pair coverage, edge preservation/reflection, and closed image | `SteinerEPPA.System.covered_pair_iff`, `supportPoint_edge_iff`, `supportPoint_image_closed` (`Family.lean`) |

## Representation and scope

A partial Steiner system is represented by a symmetric ternary relation on distinct vertices with unique third points. Sets are predicates, and support families are predicates on predicates. Finiteness is witnessed by an exhaustive list of vertices. The descending-rank maximum-plus-one algorithm produces an actual finite list of closed sets, with equal upper counts for closed sets of equal cardinality and with every closed set appearing. The ordinary uniform hypergraph construction uses the finite family of k-subsets, incidence-restricted Boolean valuations, and coherent permutations obtained by fixed-number matching of complements.

The actual balanced closed-set list is used in the ordinary parity valuation construction. The induced-base condition and the closed embedding into the three-cover family are proved, not assumed. Trace-class matching is by fixed numbers, with the full-domain trace class discarded when restricting to the union of supports. The top-level theorem `System.coherent_eppa` has only finite enumeration as a hypothesis. Cameron's equivariant completion interface is now proved by the binary-vector Pasch construction, including exact inducedness, compatibility of different trades (and independence of their orderings), finiteness, and the homomorphic coordinate-permutation action. Therefore the complete-system theorem is also unconditional. The general simultaneous Pasch-switch lemma is available for the smaller witness section. Both upper bounds on the concrete balanced list are proved: the general one using the paper's factorial recurrence and its exact closed-form sum, the complete-system one in denominator-cleared form with the exact binomial exponent. The majority-support inequality, size lower bound on the list, and binary union-tag separation are also proved. The actual linear lift of the ordinary extensions to the entire binary vector space is now proved, including additivity, invertibility, equivariance of encoding, the fixed empty-set tag, and coherence. The readable integer asymptotic bounds and the arithmetic of the smaller-witness size inequality are proved from the displayed ordinary cardinality formula. The smaller-witness construction itself is now kernel-checked: projectionwise fibre interchanges preserve unique pair coverage, all four old triples of each Pasch trade exist, the trades are compatible and equivariant, and the resulting complete system induces the partial witness with coherent choices of automorphisms. The actual incidence-restricted coordinate count is checked and the product has an exhaustive list of length at most (2^d-1)^2 with the paper’s binomial d. The exact count of parity-satisfying lifts is now checked by a fixed-coordinate Boolean involution. An exhaustive duplicate-free enumeration identifies the ordinary edge count with the manuscript formula; the smaller complete witness has order below its fourth power. The integer size bounds apply to the actual canonical balanced-list witness. `AdmissibleOrders.lean` checks the deduction of the all-large-orders corollary, with Cameron (2005), Theorem 2 and its stated strengthening explicitly supplied as the only external mathematical hypothesis (`CameronLargeOrders`); the external theorem itself is not formalized.

## Reproduction

```
bash scripts/verify_release_candidate.sh
```

This cleans the local Lake build, builds all production modules, checks warnings, prints the axioms of the 255 named declarations and checks that only Lean's standard classical axioms occur. The exact-head CI workflow uploads build and axiom logs. Repository code contains no `sorry` or custom axioms.

The Lean development uses ChatGPT 6.2 Sol with Jan Hubička. The manuscript's AI statement is separate; kernel checking does not by itself establish the correspondence of every mathematical statement in the manuscript.
