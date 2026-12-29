# Mathematical statements

## Definitions

A partial Steiner triple system is represented by a symmetric, irreflexive
ternary relation with unique third points. A complete system has a third
point for every pair of distinct points. A closed subset contains the third
point of every pair in the subset whenever that third point exists in the
ambient system. Partial automorphisms are isomorphisms between closed
subsystems. These definitions are in
[`Basic.lean`](https://github.com/janhubicka/lean-steiner-EPPA/blob/main/SteinerEPPA/Basic.lean).

A coherent EPPA witness for a finite system is a finite extension together
with an assignment taking each partial automorphism to an automorphism of
the extension, extending it on its domain and respecting compositions
between matching domain and range subsystems. The embedding has closed image.
The qualitative results use exhaustive finite lists, with a separate
treatment of the empty carrier.

## Main results

Declaration names below use the `SteinerEPPA` namespace.

| Result | Lean declaration | Source |
| --- | --- | --- |
| Coherent EPPA for finite uniform hypergraphs, with exact edge count and independence of totalisation | `Parity.ordinary_uniform_coherent_eppa_with_size` | [ValuationCount](https://github.com/janhubicka/lean-steiner-EPPA/blob/main/SteinerEPPA/ValuationCount.lean) |
| Coherent EPPA for finite partial Steiner triple systems | `System.coherent_eppa` | [SteinerWitness](https://github.com/janhubicka/lean-steiner-EPPA/blob/main/SteinerEPPA/SteinerWitness.lean) |
| Canonical partial witness, including exact size | `System.canonical_partial_witness_with_size` | [ValuationCount](https://github.com/janhubicka/lean-steiner-EPPA/blob/main/SteinerEPPA/ValuationCount.lean) |
| Equivariant completion of finite partial systems | `Cameron.equivariant_completion` | [Cameron](https://github.com/janhubicka/lean-steiner-EPPA/blob/main/SteinerEPPA/Cameron.lean) |
| Coherent EPPA for finite complete Steiner triple systems | `Cameron.complete_coherent_eppa` | [Cameron](https://github.com/janhubicka/lean-steiner-EPPA/blob/main/SteinerEPPA/Cameron.lean) |
| Complete witness of order less than the fourth power of the ordinary witness size | `System.canonical_smaller_complete_order` | [CameronOrders](https://github.com/janhubicka/lean-steiner-EPPA/blob/main/SteinerEPPA/CameronOrders.lean) |
| All admissible orders beyond the explicit threshold, relative to Doyen–Wilson | `System.canonical_complete_sizes_of_DoyenWilson` | [CameronOrders](https://github.com/janhubicka/lean-steiner-EPPA/blob/main/SteinerEPPA/CameronOrders.lean) |

## Quantitative bounds

Write n for the nonzero order of the input system, m for the length of
the balanced list of closed sets, and k for their common point-incidence
count. The canonical ordinary witness has exactly

```
N = choose(m, k) * 2^(k * choose(m-1, k-1) - 1).
```

For partial systems, the formalization gives the explicit upper bound
`N ≤ 2^(2^(6*n!))`. For complete systems, put
`h = floor(log2(n+1))`. Then the checked bound is
`N ≤ 2^(2^(2^(h*(h+3)/2+1)))`, with integer arithmetic throughout.
See `System.canonical_ordinary_bound` and
`System.canonical_ordinary_complete_bound`.

For complete systems of order at least 3, a complete coherent witness
of order v exists with `v < N^4`. For every admissible order w with
`w > 6*N^8`, a complete coherent witness of order w exists, provided
Doyen–Wilson's subsystem-existence theorem is assumed. The quantitative
statements concern the actual canonical witnesses, not unrelated numerical
expressions. Formalized bounds are integer inequalities; the manuscript's
big-O expressions are their readable mathematical interpretation.

## External hypothesis

[`CameronOrders.DoyenWilson`](https://github.com/janhubicka/lean-steiner-EPPA/blob/main/SteinerEPPA/CameronOrders.lean)
represents the classical subsystem-existence theorem. The large-order
results take this proposition as an argument. Neither of the main
qualitative EPPA results nor the existence of the smaller complete witness
requires it. See [Validation markers](Validation-markers) for the corresponding
relative links.
