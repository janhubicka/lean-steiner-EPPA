import SteinerEPPA.Matching

namespace SteinerEPPA.Parity

variable {α : Type u}

/-- A partial isomorphism of the ordinary uniform hypergraph. The set images
of candidates contained in its domain preserve and reflect the edge bit. -/
def PartialIso (ground : List α) (k : Nat) (E : Candidate ground k → Bool)
    {P Q : α → Bool} (p : Matching.PartialMap P Q) : Prop :=
  ∀ T U : Candidate ground k, (∀ i, T.val i = true → P i = true) →
    (∀ j, U.val j = true ↔ ∃ i, T.val i = true ∧ p.forward i = j) → E U = E T

/-- The extension of a partial permutation relabels candidates in the domain
exactly as the original partial permutation does. -/
theorem candidateRelabel_partial_image (ground : List α) (k : Nat) (hn : ground.Nodup)
    (hAll : ∀ i, i ∈ ground) {P Q : α → Bool} (p : Matching.PartialMap P Q)
    (T : Candidate ground k) (hT : ∀ i, T.val i = true → P i = true) (j : α) :
    ((candidateRelabel ground k hn hAll (Matching.extendPermutation ground hn hAll p)).candidate.forward T).val j = true ↔
    ∃ i, T.val i = true ∧ p.forward i = j := by
  let s := Matching.extendPermutation ground hn hAll p
  change T.val (s.backward j) = true ↔ _
  constructor
  · intro hj
    refine ⟨s.backward j, hj, ?_⟩
    have he := Matching.extendMap_on ground hn hAll p (s.backward j) (hT _ hj)
    exact he.symm.trans (s.rightInv j)
  · rintro ⟨i, hi, he⟩
    have H := Matching.extendMap_on ground hn hAll p i (hT i hi)
    change s.forward i = p.forward i at H
    rw [← he, ← H, s.leftInv]
    exact hi

noncomputable def uniformExtension (ground : List α) (k : Nat) (hn : ground.Nodup)
    (hAll : ∀ i, i ∈ ground) (E : Candidate ground k → Bool) {P Q : α → Bool}
    (p : Matching.PartialMap P Q) : Permutation (Vertex (incidence ground k)) :=
  extension (incidence ground k) E P Q (candidateRelabel ground k hn hAll (Matching.extendPermutation ground hn hAll p))

theorem uniformExtension_automorphism (ground : List α) (k : Nat) (hn : ground.Nodup)
    (hAll : ∀ i, i ∈ ground) (E : Candidate ground k → Bool) {P Q : α → Bool}
    (p : Matching.PartialMap P Q) (hp : PartialIso ground k E p)
    (X : Subset (Vertex (incidence ground k))) :
    EdgeFamily (incidence ground k) ground E (image (uniformExtension ground k hn hAll E p).forward X) ↔
    EdgeFamily (incidence ground k) ground E X := by
  apply extension_edgeFamily (incidence ground k) ground hn hAll
  · exact Matching.extendMap_domain ground hn hAll p
  · intro T hT
    exact hp T _ hT (candidateRelabel_partial_image ground k hn hAll p T hT)

theorem uniformExtension_extends (ground : List α) (k : Nat) (hn : ground.Nodup)
    (hAll : ∀ i, i ∈ ground) (E : Candidate ground k → Bool) {P Q : α → Bool}
    (p : Matching.PartialMap P Q) (i : α) (hi : P i = true) :
    (uniformExtension ground k hn hAll E p).forward (baseVertex (incidence ground k) i) =
      baseVertex (incidence ground k) (p.forward i) := by
  unfold uniformExtension
  rw [extension_extends _ E P Q _ (Matching.extendMap_domain ground hn hAll p) i hi]
  change baseVertex (incidence ground k) (Matching.extendMap ground hn hAll p i) = _
  rw [Matching.extendMap_on ground hn hAll p i hi]

theorem uniformExtension_coherent (ground : List α) (k : Nat) (hn : ground.Nodup)
    (hAll : ∀ i, i ∈ ground) (E : Candidate ground k → Bool) {P Q R : α → Bool}
    (p : Matching.PartialMap P Q) (q : Matching.PartialMap Q R) (a : Vertex (incidence ground k)) :
    (uniformExtension ground k hn hAll E (q.comp p)).forward a =
      (uniformExtension ground k hn hAll E q).forward ((uniformExtension ground k hn hAll E p).forward a) := by
  unfold uniformExtension
  rw [Matching.extendPermutation_comp, candidateRelabel_comp]
  exact extension_coherent _ E P Q R _ _ a

/-- The extension is a function of the genuine partial map, independent
of both arbitrary totalisations outside the domain. -/
theorem uniformExtension_congr (ground : List α) (k : Nat) (hn : ground.Nodup)
    (hAll : ∀ i, i ∈ ground) (E : Candidate ground k → Bool)
    {P Q : α → Bool} (p q : Matching.PartialMap P Q)
    (h : ∀ i, P i = true → p.forward i = q.forward i) :
    uniformExtension ground k hn hAll E p = uniformExtension ground k hn hAll E q := by
  unfold uniformExtension
  rw [Matching.extendPermutation_congr ground hn hAll p q h]

/-- The qualitative existence assertion of the ordinary hypergraph lemma.
The exact size formula is deliberately not included in this theorem. A
finite uniform family of predicate sets, with a coherent choice of extensions,
is obtained from every finite k-uniform hypergraph (including k=0). -/
theorem ordinary_uniform_coherent_eppa (ground : List α) (k : Nat) (hn : ground.Nodup)
    (hAll : ∀ i, i ∈ ground) (E : Candidate ground k → Bool) :
    ∃ (J : Type u) (B : Subset (Subset J)) (embed : α → J)
      (extend : ∀ (P Q : α → Bool), Matching.PartialMap P Q → Permutation J),
      (∃ L : List J, ∀ j, j ∈ L) ∧ Function.Injective embed ∧
      (∀ X, B X → ∃ L : List J, L.Nodup ∧ L.length = k ∧ (∀ j, X j ↔ j ∈ L)) ∧
      (∀ T : Candidate ground k, B (image embed (fun i => T.val i = true)) ↔ E T = true) ∧
      (∀ P Q p, PartialIso ground k E p →
        (∀ X, B (image (extend P Q p).forward X) ↔ B X) ∧
        (∀ i, P i = true → (extend P Q p).forward (embed i) = embed (p.forward i))) ∧
      (∀ P Q R p q j, (extend P R (q.comp p)).forward j = (extend Q R q).forward ((extend P Q p).forward j)) ∧
      (∀ P Q p q, (∀ i, P i = true → p.forward i = q.forward i) → extend P Q p = extend P Q q) := by
  refine ⟨Vertex (incidence ground k), EdgeFamily (incidence ground k) ground E,
    baseVertex (incidence ground k), (fun P Q p => uniformExtension ground k hn hAll E p), ?_,
    baseVertex_injective _, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨vertexEnum (incidence ground k) ground (candidateEnum ground k),
      vertexEnum_complete _ _ _ hAll (candidateEnum_complete ground k hAll)⟩
  · intro X hX
    obtain ⟨T, v, rfl, _⟩ := hX
    exact ⟨liftList ground k T v, liftList_nodup ground k T v hn, liftList_length ground k T v,
      fun j => (mem_liftList ground k T v hAll j).symm⟩
  · intro T
    rw [image_base, edgeFamily_base_iff]
  · intro P Q p hp
    exact ⟨uniformExtension_automorphism ground k hn hAll E p hp,
      uniformExtension_extends ground k hn hAll E p⟩
  · intro P Q R p q j
    exact uniformExtension_coherent ground k hn hAll E p q j
  · intro P Q p q h
    exact uniformExtension_congr ground k hn hAll E p q h

end SteinerEPPA.Parity
