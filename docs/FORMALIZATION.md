# Mathematical validation guide

This document describes the formalization accompanying *Coherent EPPA for
partial and complete Steiner triple systems* by Sofia Brenner and Jan Hubička.
The manuscript is maintained separately in
[Otto-simplified](https://github.com/janhubicka/Otto-simplified/blob/main/steiner-parity.tex).
The source of truth for the 29 manuscript markers is
[manuscript-markers.json](manuscript-markers.json). Its named declarations and
anchor locations are checked against Lean's complete project axiom inventory.

## Representation and scope

- A partial Steiner triple system is a symmetric, irreflexive ternary relation
  with unique third points, as in `System` (`Basic.lean`). Completeness is
  existence of a third point for each distinct pair. Substructures used for
  partial automorphisms are closed, not merely induced.
- Finiteness is an exhaustive list; a cardinality claim additionally requires
  a duplicate-free list. The use of `List` records repeated closed sets in the
  construction literally, without a dependence on Mathlib.
- `ClosedCode` consists of Boolean characteristic functions satisfying
  closedness. Every closed subset has such a characteristic function by
  classical decidability. `PartialMap.ofSubtype` and
  `System.PartialAuto.ofSubtype` represent intrinsic bijections of subtypes
  using total functions; the extension is independent of arbitrary outside
  values (`uniformExtension_congr`, `Prepared.extend_congr`).
- Edges in the ordinary uniform hypergraph are predicate sets; each has a
  duplicate-free list of length k. The quantitative lemma assumes positive k
  exactly as the manuscript does. Its exact number of hyperedges is checked.
- The canonical partial witness uses the actual descending-rank balanced list.
  `canonical_partial_witness_with_size` packages its coherent EPPA structure
  and exact size in one theorem. The general partial and complete EPPA
  statements include the empty carrier as a harmless extra case.
- The smaller complete witness is constructed, not assumed, and its actual
  order is strictly less than the fourth power of the ordinary witness size.
  The quantitative complete-system theorem assumes source order at least 3.
- The readable asymptotic statements are checked through explicit integer
  bounds involving factorial, integer log2, and powers. No real-valued
  asymptotic library is used; the printed big-O notation is the mathematical
  interpretation of these explicit majorants.
- The proof of Cameron's large-orders extension is checked from the
  Doyen–Wilson subsystem-existence theorem (1973). This proposition is supplied
  as an explicit hypothesis, not introduced as an axiom. Both qualitative
  coherent EPPA results and the smaller-witness order bound are unconditional.

## Proof architecture

The construction starts with `Basic`, `Supports` and `Family`, then builds
balanced closed-set enumeration (`Balance`, `FiniteSets`) and ordinary parity
valuations (`Parity`, `Ordinary`, `Uniform`, `Matching`, `UniformEPPA`).
Trace-class counting and matching (`TraceCounts`, `TraceTransport`,
`TraceMatching`, `SupportMatching`) supply the induced action in
`SteinerWitness`. The two completion constructions use `Cameron`, `Pasch`,
`FibreProduct`, `TaggedProduct`, `TaggedPasch`, `TaggedAction`, and
`SmallCompletion`. `Cardinality` and `ValuationCount` establish exact counts;
`Bounds`, `ListBounds`, `WitnessBounds` and `SizeArithmetic` bound them.
`AdmissibleOrders` and `CameronOrders` prove the final order statements.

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
| Sections 4 and 5: all admissible larger orders | `CameronOrders.lemma3`, `cameron_large_orders`, `System.witness_large_order_of_DoyenWilson`, `canonical_complete_sizes_of_DoyenWilson` and `canonical_readable_large_orders_of_DoyenWilson` (`CameronOrders.lean`); relative only to Doyen–Wilson (1973) |
| Sections 2 and 5: exact binomial candidate counts, actual product order bound | `Parity.candidateEnum_length`, `candidateEnum_incident_count`, `System.Prepared.smallSystem_binomial_order_bound`, `smallSystem_formula_order_bound` (`Cardinality.lean`); `canonical_smaller_witness_cardinality` (`ValuationCount.lean`) compares the actual enumerated cardinalities |
| Section 2: cancellation in the coherence calculation | `SteinerEPPA.conjugated_composition` (`SteinerEPPA/Coherence.lean`); assumes coherence of the underlying permutations and the flip involution |
| Section 3: three-cover test defines a partial Steiner triple system | `SteinerEPPA.FamilyPoint.system`, `edge_unique` (`SteinerEPPA/Family.lean`) |
| Section 3, equation (2): support inclusion iff closure | `SteinerEPPA.System.support_subset_iff_closure` (`SteinerEPPA/Supports.lean`), assuming closedness and intersection representation |
| Supports nonempty and injective | `SteinerEPPA.System.support_nonempty`, `support_injective` (`Supports.lean`) |
| Closure of a pair consists of the pair and its possible third point | `SteinerEPPA.System.closure_pair` (`Basic.lean`) |
| Induced-family hypothesis gives the pair-trace condition | `SteinerEPPA.System.pairTrace_of_induced` (`Family.lean`) |
| Verification: pair coverage, edge preservation/reflection, and closed image | `SteinerEPPA.System.covered_pair_iff`, `supportPoint_edge_iff`, `supportPoint_image_closed` (`Family.lean`) |


## Verification boundaries

The repository audit distinguishes kernel checking from human correspondence review. It checks every visible project-owned constant using Lean’s transitive axiom collector, and records inaccessible compiler-generated constants separately rather than counting them as directly audited. The strict release gate also requires a fresh kernel replay, source hygiene and import closure, a checked manuscript-marker inventory, and regression tests. No claim is made that every sentence of the manuscript is a separate Lean theorem, nor that the classical Doyen–Wilson theorem was reproved.
