# Validation markers

The manuscript contains 29 margin links: 26 directly verified statements and
three statements checked relative to Doyen–Wilson. There are no partial
verification markers. The links point to a full commit SHA, not a moving
branch. The table below points to those anchors at the manuscript’s pinned
revision, which passed the full strict release audit.

A marker identifies a principal declaration and may have additional
companion declarations covering the surrounding argument. The full
[machine-readable crosswalk](https://github.com/janhubicka/lean-steiner-EPPA/blob/main/docs/manuscript-markers.json)
records all 55 distinct declaration names, labels and source anchors.
The relative markers do not identify unproved Lean holes: the conclusions
are kernel-checked from the explicitly stated classical theorem.

| TeX line | Status | Lean anchor |
| ---: | --- | --- |
| 117 | Verified | [`System.coherent_eppa`](https://github.com/janhubicka/lean-steiner-EPPA/blob/46582f48d677edb51d9e9c0c5888d8ce1cef10d6/SteinerEPPA/SteinerWitness.lean#L282) |
| 180 | Verified | [`Parity.ordinary_uniform_coherent_eppa_with_size`](https://github.com/janhubicka/lean-steiner-EPPA/blob/46582f48d677edb51d9e9c0c5888d8ce1cef10d6/SteinerEPPA/ValuationCount.lean#L351) |
| 203 | Verified | [`FamilyPoint.edge_unique`](https://github.com/janhubicka/lean-steiner-EPPA/blob/46582f48d677edb51d9e9c0c5888d8ce1cef10d6/SteinerEPPA/Family.lean#L42) |
| 210 | Verified | [`System.exists_balanced_closed_list`](https://github.com/janhubicka/lean-steiner-EPPA/blob/46582f48d677edb51d9e9c0c5888d8ce1cef10d6/SteinerEPPA/FiniteSets.lean#L148) |
| 217 | Verified | [`System.supportCount_eq`](https://github.com/janhubicka/lean-steiner-EPPA/blob/46582f48d677edb51d9e9c0c5888d8ce1cef10d6/SteinerEPPA/FiniteSets.lean#L216) |
| 223 | Verified | [`System.support_subset_iff_closure`](https://github.com/janhubicka/lean-steiner-EPPA/blob/46582f48d677edb51d9e9c0c5888d8ce1cef10d6/SteinerEPPA/Supports.lean#L19) |
| 225 | Verified | [`System.support_nonempty`](https://github.com/janhubicka/lean-steiner-EPPA/blob/46582f48d677edb51d9e9c0c5888d8ce1cef10d6/SteinerEPPA/Supports.lean#L43) |
| 242 | Verified | [`System.closure_pair`](https://github.com/janhubicka/lean-steiner-EPPA/blob/46582f48d677edb51d9e9c0c5888d8ce1cef10d6/SteinerEPPA/Basic.lean#L74) |
| 243 | Verified | [`System.Prepared.embed_edge_iff`](https://github.com/janhubicka/lean-steiner-EPPA/blob/46582f48d677edb51d9e9c0c5888d8ce1cef10d6/SteinerEPPA/SteinerWitness.lean#L141) |
| 252 | Verified | [`System.PartialAuto.trace_class_count`](https://github.com/janhubicka/lean-steiner-EPPA/blob/46582f48d677edb51d9e9c0c5888d8ce1cef10d6/SteinerEPPA/TraceTransport.lean#L208) |
| 261 | Verified | [`System.Prepared.extend_coherent`](https://github.com/janhubicka/lean-steiner-EPPA/blob/46582f48d677edb51d9e9c0c5888d8ce1cef10d6/SteinerEPPA/SteinerWitness.lean#L205) |
| 452 | Verified | [`SizeArithmetic.balancedList_factorial_sum_bound`](https://github.com/janhubicka/lean-steiner-EPPA/blob/46582f48d677edb51d9e9c0c5888d8ce1cef10d6/SteinerEPPA/SizeArithmetic.lean#L216) |
| 458 | Verified | [`System.closed_growth`](https://github.com/janhubicka/lean-steiner-EPPA/blob/46582f48d677edb51d9e9c0c5888d8ce1cef10d6/SteinerEPPA/Bounds.lean#L20) |
| 475 | Verified | [`System.balancedList_complete_bound`](https://github.com/janhubicka/lean-steiner-EPPA/blob/46582f48d677edb51d9e9c0c5888d8ce1cef10d6/SteinerEPPA/ListBounds.lean#L550) |
| 488 | Verified | [`System.canonical_ordinary_bound`](https://github.com/janhubicka/lean-steiner-EPPA/blob/46582f48d677edb51d9e9c0c5888d8ce1cef10d6/SteinerEPPA/ValuationCount.lean#L409) |
| 501 | Verified | [`Cameron.complete_coherent_eppa`](https://github.com/janhubicka/lean-steiner-EPPA/blob/46582f48d677edb51d9e9c0c5888d8ce1cef10d6/SteinerEPPA/Cameron.lean#L572) |
| 518 | Verified | [`Cameron.equivariant_completion`](https://github.com/janhubicka/lean-steiner-EPPA/blob/46582f48d677edb51d9e9c0c5888d8ce1cef10d6/SteinerEPPA/Cameron.lean#L566) |
| 550 | Relative to Doyen–Wilson | [`System.witness_large_order_of_DoyenWilson`](https://github.com/janhubicka/lean-steiner-EPPA/blob/46582f48d677edb51d9e9c0c5888d8ce1cef10d6/SteinerEPPA/CameronOrders.lean#L346) |
| 576 | Verified | [`Pasch.pair_coverage`](https://github.com/janhubicka/lean-steiner-EPPA/blob/46582f48d677edb51d9e9c0c5888d8ce1cef10d6/SteinerEPPA/Pasch.lean#L34) |
| 610 | Relative to Doyen–Wilson | [`System.canonical_complete_sizes_of_DoyenWilson`](https://github.com/janhubicka/lean-steiner-EPPA/blob/46582f48d677edb51d9e9c0c5888d8ce1cef10d6/SteinerEPPA/CameronOrders.lean#L394) |
| 615 | Verified | [`System.Prepared.smallSystem_binomial_order_bound`](https://github.com/janhubicka/lean-steiner-EPPA/blob/46582f48d677edb51d9e9c0c5888d8ce1cef10d6/SteinerEPPA/Cardinality.lean#L306) |
| 631 | Verified | [`Parity.triple_tag_identifies`](https://github.com/janhubicka/lean-steiner-EPPA/blob/46582f48d677edb51d9e9c0c5888d8ce1cef10d6/SteinerEPPA/UnionTags.lean#L180) |
| 638 | Verified | [`Parity.codeExtension_add`](https://github.com/janhubicka/lean-steiner-EPPA/blob/46582f48d677edb51d9e9c0c5888d8ce1cef10d6/SteinerEPPA/CodeAction.lean#L173) |
| 659 | Verified | [`TaggedProduct.Data.outer_edge`](https://github.com/janhubicka/lean-steiner-EPPA/blob/46582f48d677edb51d9e9c0c5888d8ce1cef10d6/SteinerEPPA/TaggedProduct.lean#L196) |
| 667 | Verified | [`TaggedProduct.Data.blocks_compatible`](https://github.com/janhubicka/lean-steiner-EPPA/blob/46582f48d677edb51d9e9c0c5888d8ce1cef10d6/SteinerEPPA/TaggedPasch.lean#L209) |
| 677 | Verified | [`System.Prepared.smaller_witness`](https://github.com/janhubicka/lean-steiner-EPPA/blob/46582f48d677edb51d9e9c0c5888d8ce1cef10d6/SteinerEPPA/SmallCompletion.lean#L224) |
| 684 | Verified | [`System.balancedList_support_majority`](https://github.com/janhubicka/lean-steiner-EPPA/blob/46582f48d677edb51d9e9c0c5888d8ce1cef10d6/SteinerEPPA/WitnessBounds.lean#L188) |
| 691 | Verified | [`System.canonical_smaller_complete_order`](https://github.com/janhubicka/lean-steiner-EPPA/blob/46582f48d677edb51d9e9c0c5888d8ce1cef10d6/SteinerEPPA/CameronOrders.lean#L376) |
| 698 | Relative to Doyen–Wilson | [`System.canonical_readable_large_orders_of_DoyenWilson`](https://github.com/janhubicka/lean-steiner-EPPA/blob/46582f48d677edb51d9e9c0c5888d8ce1cef10d6/SteinerEPPA/CameronOrders.lean#L363) |

The TeX line numbers identify source locations, not printed pages or
theorem numbers. For the verification procedure and how to check a different
revision, see [Reproducing the verification](Reproducing-the-verification).
