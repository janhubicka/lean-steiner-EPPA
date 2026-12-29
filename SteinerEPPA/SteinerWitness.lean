import SteinerEPPA.SupportMatching
import SteinerEPPA.FamilyAutomorphism

namespace SteinerEPPA.System

open Parity

variable {α : Type u} (M : System α)

/-- The finite balanced list used by the paper's construction. -/
structure Prepared where
  ground : List α
  nodup : ground.Nodup
  allGround : ∀ x, x ∈ ground
  x₀ : α
  closedList : List M.ClosedCode
  allClosed : ∀ F, F ∈ closedList
  balanced : M.Balanced ground closedList

namespace Prepared

variable {M} (d : M.Prepared)

abbrev I := Fin d.closedList.length
def indices : List d.I := List.finRange d.closedList.length
def k : Nat := M.supportCount d.closedList d.x₀
abbrev Candidate := Parity.Candidate d.indices d.k
abbrev J := Vertex (incidence d.indices d.k)
noncomputable def F : d.Candidate → Bool := M.supportEdge d.closedList d.k
noncomputable def B : Subset (Subset d.J) := EdgeFamily (incidence d.indices d.k) d.indices d.F
def base : d.I → d.J := baseVertex (incidence d.indices d.k)
theorem indices_nodup : d.indices.Nodup := List.nodup_finRange _
theorem indices_all (i : d.I) : i ∈ d.indices := List.mem_finRange i
theorem base_injective : Function.Injective d.base := baseVertex_injective _

theorem k_pos : 0 < d.k := M.supportCount_pos d.closedList d.allClosed d.x₀

def supportCandidate (x : α) : d.Candidate :=
  ⟨M.supportCode d.closedList x, (M.supportCode_count d.closedList x).trans
    (M.supportCount_eq d.ground d.nodup d.allGround d.closedList d.balanced x d.x₀)⟩

/-- On the lifted ground, points outside the zero-valuation copy are in
every closed set. Thus the supports are precisely the images of the old
supports in that copy. -/
def closedFamily (j : d.J) : Subset α :=
  fun x => ∀ i, d.base i = j → M.closedListFamily d.closedList i x

theorem closedFamily_closed (j : d.J) : M.Closed (d.closedFamily j) := by
  intro a b c he ha hb i hi
  exact M.closedList_closed d.closedList i he (ha i hi) (hb i hi)

theorem closedFamily_base (i : d.I) (x : α) :
    d.closedFamily (d.base i) x ↔ M.closedListFamily d.closedList i x := by
  constructor
  · intro h; exact h i rfl
  · intro h j hj; exact (d.base_injective hj).symm ▸ h

theorem closedFamily_rep : M.IntersectionRepresentation d.closedFamily := by
  intro S hS
  obtain ⟨K, hK⟩ := M.closedList_intersection d.closedList d.allClosed S hS
  refine ⟨image d.base K, ?_⟩
  intro x
  constructor
  · intro hx j hj
    obtain ⟨i, hi, rfl⟩ := hj
    exact (d.closedFamily_base i x).2 ((hK x).1 hx i hi)
  · intro hx
    apply (hK x).2
    intro i hi
    exact (d.closedFamily_base i x).1 (hx (d.base i) ⟨i, hi, rfl⟩)

theorem support_image (x : α) :
    support d.closedFamily x =
      image d.base (fun i => (d.supportCandidate x).val i = true) := by
  classical
  funext j
  apply propext
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    apply h
    intro i hi
    apply Classical.byContradiction
    intro hC
    exact hn ⟨i, (M.supportCode_iff d.closedList x i).2 hC, hi⟩
  · rintro ⟨i, hi, rfl⟩ h
    exact (M.supportCode_iff d.closedList x i).1 hi (h i rfl)

theorem support_edge (x : α) : d.B (support d.closedFamily x) := by
  rw [d.support_image x]
  change EdgeFamily (incidence d.indices d.k) d.indices d.F
    (image (baseVertex (incidence d.indices d.k)) (fun i => (d.supportCandidate x).val i = true))
  rw [image_base, edgeFamily_base_iff]
  exact (M.supportEdge_iff _ _ _).2 ⟨x, rfl⟩

def embed (x : α) : FamilyPoint d.B := supportPoint d.closedFamily d.B d.support_edge x

/-- An edge of the ordinary witness contained in the zero-valuation
ground is itself the support of an old Steiner vertex. -/
theorem induced_base (W : FamilyPoint d.B) (hW : Included W.val (image d.base (fun _ => True))) :
    ∃ x, W = d.embed x := by
  obtain ⟨T, v, hT, hpar⟩ := W.property
  have he (i : d.I) (hi : T.val i = true) : vertexAt (incidence d.indices d.k) v i = d.base i := by
    have hh : W.val (vertexAt (incidence d.indices d.k) v i) := by
      rw [hT]; exact ⟨i, hi, rfl⟩
    obtain ⟨j, _, hj⟩ := hW hh
    have hj' : j = i := congrArg Vertex.point hj
    subst j
    exact hj.symm
  have hbase : W.val = image d.base (fun i => T.val i = true) := by
    rw [hT]
    funext a
    apply propext
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, hi, (he i hi).symm⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, hi, (he i hi).symm⟩
  have hb : d.B (image d.base (fun i => T.val i = true)) := hbase ▸ W.property
  change EdgeFamily (incidence d.indices d.k) d.indices d.F
    (image (baseVertex (incidence d.indices d.k)) (fun i => T.val i = true)) at hb
  rw [image_base, edgeFamily_base_iff] at hb
  obtain ⟨x, hx⟩ := (M.supportEdge_iff _ _ T).1 hb
  refine ⟨x, Subtype.ext ?_⟩
  change W.val = support d.closedFamily x
  rw [d.support_image x, hbase]
  exact congrArg (fun f : d.I → Bool => image d.base (fun i => f i = true)) hx

theorem pairTrace : PairTrace d.closedFamily d.B d.support_edge := by
  apply pairTrace_of_induced d.closedFamily d.B d.support_edge (image d.base (fun _ => True))
  · intro x j hj
    rw [d.support_image x] at hj
    obtain ⟨i, _, rfl⟩ := hj
    exact ⟨i, trivial, rfl⟩
  · exact d.induced_base

theorem embed_injective : Function.Injective d.embed :=
  M.supportPoint_injective d.closedFamily d.B d.support_edge d.closedFamily_closed d.closedFamily_rep

theorem embed_edge_iff (x y z : α) :
    FamilyPoint.Edge (d.embed x) (d.embed y) (d.embed z) ↔ M.edge x y z :=
  M.supportPoint_edge_iff d.closedFamily d.B d.support_edge d.closedFamily_closed d.closedFamily_rep
    d.pairTrace x y z

theorem embed_closed : (FamilyPoint.system d.B).Closed (fun W => ∃ x, W = d.embed x) :=
  supportPoint_image_closed d.closedFamily d.B d.support_edge d.pairTrace

/-- Witness's finite vertex family, enumerated on the finite lifted ground. -/
theorem finite_witness : ∃ K : List (FamilyPoint d.B), ∀ W, W ∈ K := by
  let Jlist := vertexEnum (incidence d.indices d.k) d.indices (candidateEnum d.indices d.k)
  have hJ : ∀ j, j ∈ Jlist :=
    vertexEnum_complete _ _ _ d.indices_all (candidateEnum_complete _ _ d.indices_all)
  exact ⟨FamilyPoint.enum Jlist d.B, FamilyPoint.enum_complete Jlist hJ⟩

variable {D E H : M.ClosedCode}

noncomputable def ordinaryExtend (p : M.PartialAuto D E) : Permutation d.J :=
  uniformExtension d.indices d.k d.indices_nodup d.indices_all d.F
    (p.supportMap d.ground d.nodup d.allGround d.closedList d.balanced)

theorem ordinaryExtend_preserves (p : M.PartialAuto D E) (X : Subset d.J) :
    d.B (image (d.ordinaryExtend p).forward X) ↔ d.B X :=
  uniformExtension_automorphism d.indices d.k d.indices_nodup d.indices_all d.F _
    (p.supportMap_partialIso d.ground d.nodup d.allGround d.closedList d.balanced d.k d.allClosed) X

theorem ordinaryExtend_on (p : M.PartialAuto D E) (i : d.I)
    (hi : M.unionCode d.closedList D i = true) :
    (d.ordinaryExtend p).forward (d.base i) =
      d.base (p.traceMatch d.ground d.nodup d.allGround d.closedList d.balanced i) :=
  uniformExtension_extends d.indices d.k d.indices_nodup d.indices_all d.F _ i hi

noncomputable def extend (p : M.PartialAuto D E) : Permutation (FamilyPoint d.B) :=
  FamilyPoint.perm (d.ordinaryExtend p) (d.ordinaryExtend_preserves p)

theorem extend_edge_iff (p : M.PartialAuto D E) (X Y Z : FamilyPoint d.B) :
    FamilyPoint.Edge ((d.extend p).forward X) ((d.extend p).forward Y) ((d.extend p).forward Z) ↔
      FamilyPoint.Edge X Y Z :=
  FamilyPoint.perm_edge_iff (d.ordinaryExtend p) (d.ordinaryExtend_preserves p) X Y Z

theorem extend_on (p : M.PartialAuto D E) (x : α) (hx : D.val x = true) :
    (d.extend p).forward (d.embed x) = d.embed (p.forward x) := by
  apply Subtype.ext
  change image (d.ordinaryExtend p).forward (support d.closedFamily x) =
    support d.closedFamily (p.forward x)
  rw [d.support_image, d.support_image]
  funext j; apply propext
  constructor
  · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    have hui : M.unionCode d.closedList D i = true :=
      (M.support_in_union_iff d.closedList d.allClosed D x).2 hx i hi
    rw [d.ordinaryExtend_on p i hui]
    exact ⟨_, (p.traceMatch_support d.ground d.nodup d.allGround d.closedList d.balanced x hx i).trans hi, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    let i := p.symm.traceMatch d.ground d.nodup d.allGround d.closedList d.balanced j
    have hij := p.symm.traceMatch_inverse d.ground d.nodup d.allGround d.closedList d.balanced j
    have hi := p.traceMatch_support d.ground d.nodup d.allGround d.closedList d.balanced x hx i
    change M.supportCode d.closedList (p.forward x) (p.traceMatch d.ground d.nodup d.allGround d.closedList d.balanced i) =
      M.supportCode d.closedList x i at hi
    rw [show p.traceMatch d.ground d.nodup d.allGround d.closedList d.balanced i = j from hij] at hi
    have hix : M.supportCode d.closedList x i = true := hi.symm.trans hj
    have hui := (M.support_in_union_iff d.closedList d.allClosed D x).2 hx i hix
    exact ⟨d.base i, ⟨i, hix, rfl⟩, (d.ordinaryExtend_on p i hui).trans (congrArg d.base hij)⟩

theorem extend_coherent (p : M.PartialAuto D E) (q : M.PartialAuto E H) (X : FamilyPoint d.B) :
    (d.extend (q.comp p)).forward X = (d.extend q).forward ((d.extend p).forward X) := by
  apply FamilyPoint.perm_comp_forward
  intro j
  unfold ordinaryExtend
  rw [PartialAuto.supportMap_comp]
  exact uniformExtension_coherent d.indices d.k d.indices_nodup d.indices_all d.F _ _ j

theorem extend_congr (p q : M.PartialAuto D E)
    (h : ∀ x, D.val x = true → p.forward x = q.forward x) (X : FamilyPoint d.B) :
    (d.extend p).forward X = (d.extend q).forward X := by
  apply Subtype.ext
  change image (d.ordinaryExtend p).forward X.val = image (d.ordinaryExtend q).forward X.val
  unfold ordinaryExtend
  rw [p.supportMap_congr d.ground d.nodup d.allGround d.closedList d.balanced q h]


end Prepared
/-- The conclusion of coherent EPPA: a finite witness, a closed induced
embedding, and a coherent choice of automorphisms extending all
partial automorphisms of the original closed substructures.
The last condition makes the choice independent of totalisations. -/
def IsCoherentWitness {β : Type} (N : System β) (e : α → β)
    (extend : ∀ D E : M.ClosedCode, M.PartialAuto D E → Permutation β) : Prop :=
    (∃ L : List β, ∀ b, b ∈ L) ∧ Function.Injective e ∧
    (∀ x y z, N.edge (e x) (e y) (e z) ↔ M.edge x y z) ∧
    N.Closed (fun b => ∃ a, b = e a) ∧
    (∀ D E p x y z, N.edge ((extend D E p).forward x) ((extend D E p).forward y)
      ((extend D E p).forward z) ↔ N.edge x y z) ∧
    (∀ D E p x, D.val x = true → (extend D E p).forward (e x) = e (p.forward x)) ∧
    (∀ D E H p q x, (extend D H (q.comp p)).forward x =
      (extend E H q).forward ((extend D E p).forward x)) ∧
    (∀ D E p q, (∀ x, D.val x = true → p.forward x = q.forward x) →
      ∀ b, (extend D E p).forward b = (extend D E q).forward b)


def CoherentEPPA : Prop :=
  ∃ (β : Type) (N : System β) (e : α → β)
      (extend : ∀ D E : M.ClosedCode, M.PartialAuto D E → Permutation β),
    M.IsCoherentWitness N e extend

/-- The concrete witness construction, independent of how the balanced
closed-set list was obtained. -/
theorem Prepared.coherentWitness (d : M.Prepared) :
    M.IsCoherentWitness (FamilyPoint.system d.B) d.embed (fun _ _ p => d.extend p) :=
  ⟨d.finite_witness,d.embed_injective,d.embed_edge_iff,d.embed_closed,
    fun _ _ p => d.extend_edge_iff p,fun _ _ p => d.extend_on p,
    fun _ _ _ p q => d.extend_coherent p q,fun _ _ p q h => d.extend_congr p q h⟩

/-- Main theorem of the paper for nonempty finite partial Steiner systems.
The witness is exactly the three-cover construction over the ordinary
parity valuation extension of the balanced closed-set support family. -/
theorem coherent_eppa_nonempty (ground : List α) (hAll : ∀ x, x ∈ ground) (x₀ : α) :
    M.CoherentEPPA := by
  classical
  let G := FiniteSets.dedup ground
  have hG : ∀ x, x ∈ G := fun x => (FiniteSets.mem_dedup ground x).2 (hAll x)
  obtain ⟨L, hL, hbal⟩ := M.exists_balanced_closed_list G hG
  let d : M.Prepared := ⟨G, FiniteSets.dedup_nodup ground, hG, x₀, L, hL, hbal⟩
  exact ⟨FamilyPoint d.B, FamilyPoint.system d.B, d.embed, fun _ _ p => d.extend p,
    d.coherentWitness⟩

/-- The empty system has the empty witness. -/
theorem coherent_eppa_empty (h : ¬ Nonempty α) : M.CoherentEPPA := by
  let empty : System Empty :=
    ⟨fun _ _ _ => False, fun h => False.elim h, fun h => h, fun h => h, fun h => False.elim h⟩
  let e : α → Empty := fun x => False.elim (h ⟨x⟩)
  let ext : Permutation Empty := ⟨id, id, fun _ => rfl, fun _ => rfl⟩
  refine ⟨Empty, empty, e, fun _ _ _ => ext, ⟨[], fun b => b.elim⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x; exact False.elim (h ⟨x⟩)
  · intro x; exact False.elim (h ⟨x⟩)
  · intro a; exact a.elim
  · intro D E p x; exact x.elim
  · intro D E p x; exact False.elim (h ⟨x⟩)
  · intro D E H p q x; exact x.elim
  · intro D E p q _ b; exact b.elim

theorem coherent_eppa (ground : List α) (hAll : ∀ x, x ∈ ground) : M.CoherentEPPA := by
  classical
  by_cases h : Nonempty α
  · exact M.coherent_eppa_nonempty ground hAll (Classical.choice h)
  · exact M.coherent_eppa_empty h

end SteinerEPPA.System
