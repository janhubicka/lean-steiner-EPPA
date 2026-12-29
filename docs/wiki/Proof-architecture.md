# Proof architecture

The project uses Lean's core and Std only. Its mathematical modules are all
imported by [SteinerEPPA.lean](https://github.com/janhubicka/lean-steiner-EPPA/blob/main/SteinerEPPA.lean).
The following guide follows the mathematical construction rather than
listing implementation details declaration by declaration.

## 1. Closed sets and a uniform family

`Basic`, `Supports` and `Family` establish closure, support inclusion and
the characterization of the Steiner relation in terms of covers by three
supports. `Balance` and `FiniteSets` construct the balanced list of closed
sets, including repeated occurrences, so all supports have the same size.

## 2. Ordinary parity valuations

`Parity`, `Ordinary`, `Uniform`, `Relabel`, `Matching` and
`UniformEPPA` implement the ordinary uniform hypergraph construction.
The partial permutations act coherently after the valuation correction;
the extension is independent of arbitrary totalisation outside the domain.
`Coherence` supplies the cancellation argument for the conjugated action.

## 3. Steiner witnesses

`TraceCounts`, `TraceTransport`, `TraceMatching` and
`SupportMatching` relate partial automorphisms to permutations of the
underlying family by matching trace classes. `FamilyAutomorphism` and
`SteinerWitness` then give the closed embedding and coherent extension.
The endpoint is `System.coherent_eppa`.

## 4. Completion

`Completion`, `Pasch` and `Cameron` construct an equivariant completion
of a finite partial system. Applying this to a partial witness of a complete
system gives `Cameron.complete_coherent_eppa`.

The smaller completion uses actual linear valuation extensions
(`UnionTags`, `CodeAction`), product fibres (`FibreProduct`, `TaggedProduct`),
and compatible simultaneous Pasch switches (`TaggedPasch`, `TaggedAction`).
`SmallCompletion` combines these into a complete coherent witness.

## 5. Cardinalities and large orders

`Bounds`, `ListBounds`, `WitnessBounds` and `SizeArithmetic` bound the
balanced list and valuation expressions. `Cardinality` and `ValuationCount`
connect these formulas to actual witness enumerations. `AdmissibleOrders`
and `CameronOrders` handle the smaller complete witness and Cameron's
large-order extension, the latter relative to Doyen–Wilson.

## Representation choices

Closed subsets are Boolean characteristic functions with a closedness
proof. Partial bijections of subtypes are represented using total
functions; independence of the outside values is proved. Finiteness is
expressed using exhaustive lists, and exact cardinalities use
duplicate-free exhaustive enumerations. The canonical balanced list
retains multiplicities. This makes the correspondence to the paper's
counting argument explicit while avoiding extraneous library dependencies.

For a declaration-level map, consult the
[formalization guide](https://github.com/janhubicka/lean-steiner-EPPA/blob/main/docs/FORMALIZATION.md)
and [Validation markers](Validation-markers).
