# Coherent EPPA for Steiner triple systems

This wiki accompanies [the Lean 4 formalization](https://github.com/janhubicka/lean-steiner-EPPA)
of *Coherent EPPA for partial and complete Steiner triple systems* by Sofia
Brenner and Jan Hubička.

The main mathematical result is that every finite partial Steiner triple
system has a finite coherent EPPA witness; every finite complete Steiner
triple system also has such a witness within the class of complete systems.
The formalization includes the ordinary uniform hypergraph construction,
the valuation construction for Steiner systems, equivariant completion,
and quantitative bounds for the witness orders.

## Contents

- [Mathematical statements](Mathematical-statements): definitions, main
  declarations, exact sizes, and the scope of external hypotheses.
- [Proof architecture](Proof-architecture): how the modules implement the
  construction and its size estimates.
- [Validation markers](Validation-markers): the manuscript-to-Lean correspondence.
- [Reproducing the verification](Reproducing-the-verification): how to build
  and audit a pinned revision.

## Scope of verification

Both qualitative coherent EPPA theorems and the smaller complete witness
bound are proved without external mathematical hypotheses. The result on
all sufficiently large admissible orders is relative to the classical
Doyen–Wilson subsystem-existence theorem, which is an explicit hypothesis
in Lean, not an added axiom. The construction deriving the large-order
result from that theorem is formalized.

## Authorship and license

The Lean formalization was carried out by **Jan Hubička** using **OpenAI
ChatGPT 6.2 Sol**. The assistant contributed to mathematical representations,
definitions and Lean proofs, auxiliary results, verification scripts and
documentation. Lean's kernel checks the resulting declarations. The article
has its own AI-assistance statement.

The software is distributed under the
[Apache License, Version 2.0](https://github.com/janhubicka/lean-steiner-EPPA/blob/main/LICENSE).
Please cite the [software and its exact revision](https://github.com/janhubicka/lean-steiner-EPPA/blob/main/CITATION.cff)
as well as the separate mathematical article.
