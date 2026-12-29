import SteinerEPPA.Supports

namespace SteinerEPPA

variable {ι : Type v}

abbrev FamilyPoint (B : Subset (Subset ι)) := {X : Subset ι // B X}

namespace FamilyPoint

variable {B : Subset (Subset ι)}

def Covered (X Y : FamilyPoint B) : Subset (FamilyPoint B) :=
  fun W => Included W.val (Union X.val Y.val)

def CoverThree (X Y Z : FamilyPoint B) : Prop :=
  ∀ W, Covered X Y W ↔ W = X ∨ W = Y ∨ W = Z

def Edge (X Y Z : FamilyPoint B) : Prop :=
  (X ≠ Y ∧ Y ≠ Z ∧ Z ≠ X) ∧
  CoverThree X Y Z ∧ CoverThree Y Z X ∧ CoverThree Z X Y

theorem covered_comm (X Y W : FamilyPoint B) :
    Covered X Y W ↔ Covered Y X W := by
  constructor <;> intro h i hi <;> exact (h hi).symm

theorem coverThree_swap {X Y Z : FamilyPoint B} (h : CoverThree X Y Z) :
    CoverThree Y X Z := by
  intro W
  rw [covered_comm, h W]
  simp only [or_left_comm]

theorem edge_swap {X Y Z : FamilyPoint B} (h : Edge X Y Z) : Edge Y X Z := by
  exact ⟨⟨h.1.1.symm, h.1.2.2.symm, h.1.2.1.symm⟩,
    coverThree_swap h.2.1, coverThree_swap h.2.2.2, coverThree_swap h.2.2.1⟩

theorem edge_rotate {X Y Z : FamilyPoint B} (h : Edge X Y Z) : Edge Y Z X := by
  exact ⟨⟨h.1.2.1, h.1.2.2, h.1.1⟩, h.2.2.1, h.2.2.2, h.2.1⟩

/-- The three-cover test is a partial Steiner triple system, without any
uniformity hypothesis on B. This is the uniqueness assertion after (1). -/
theorem edge_unique {X Y Z W : FamilyPoint B} (h : Edge X Y Z) (h' : Edge X Y W) :
    Z = W := by
  have hw : Covered X Y W := (h'.2.1 W).2 (Or.inr (Or.inr rfl))
  rcases (h.2.1 W).1 hw with he | he | he
  · exact False.elim (h'.1.2.2 he)
  · exact False.elim (h'.1.2.1 he.symm)
  · exact he.symm

def system (B : Subset (Subset ι)) : System (FamilyPoint B) where
  edge := Edge
  distinct := fun h => h.1
  swap := edge_swap
  rotate := edge_rotate
  unique := edge_unique

end FamilyPoint

namespace System

variable {α : Type u} (M : System α) (C : ι → Subset α)
variable (B : Subset (Subset ι)) (hB : ∀ x, B (support C x))

/-- The original vertex represented by its support. -/
def supportPoint (x : α) : FamilyPoint B := ⟨support C x, hB x⟩

theorem supportPoint_injective (hc : ∀ i, M.Closed (C i))
    (hr : M.IntersectionRepresentation C) : Function.Injective (supportPoint C B hB) := by
  intro x y he
  exact M.support_injective C hc hr (congrArg Subtype.val he)

/-- The induced-family condition used in the verification: any member of
B lying in the union of two original supports is itself original.
In the manuscript this follows from B[I] = F. -/
def PairTrace : Prop := ∀ x y (W : FamilyPoint B),
  FamilyPoint.Covered (supportPoint C B hB x) (supportPoint C B hB y) W →
  ∃ z, W = supportPoint C B hB z

/-- The usual induced-subhypergraph hypothesis implies the pair-trace condition.
The base is the copy of the ground set I inside J. -/
theorem pairTrace_of_induced (base : Subset ι)
    (hs : ∀ x, Included (support C x) base)
    (hind : ∀ W : FamilyPoint B, Included W.val base → ∃ z, W = supportPoint C B hB z) :
    PairTrace C B hB := by
  intro x y W hW
  apply hind W
  intro i hi
  rcases hW hi with hx | hy
  · exact hs x hx
  · exact hs y hy

theorem covered_pair_iff (hc : ∀ i, M.Closed (C i))
    (hr : M.IntersectionRepresentation C) (ht : PairTrace C B hB)
    (x y : α) (W : FamilyPoint B) :
    FamilyPoint.Covered (supportPoint C B hB x) (supportPoint C B hB y) W ↔
    ∃ z, M.pairHull x y z ∧ W = supportPoint C B hB z := by
  constructor
  · intro hw
    obtain ⟨z, rfl⟩ := ht x y W hw
    exact ⟨z, (M.support_subset_pair_iff C hc hr x y z).1 hw, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact (M.support_subset_pair_iff C hc hr x y z).2 hz

theorem coverThree_of_edge (hc : ∀ i, M.Closed (C i))
    (hr : M.IntersectionRepresentation C) (ht : PairTrace C B hB)
    {x y z : α} (he : M.edge x y z) :
    FamilyPoint.CoverThree (supportPoint C B hB x) (supportPoint C B hB y)
      (supportPoint C B hB z) := by
  intro W
  rw [M.covered_pair_iff C B hB hc hr ht]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rcases hw with rfl | rfl | hw
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · have h := M.unique hw he
      subst w
      exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl)
    · exact ⟨x, Or.inl rfl, rfl⟩
    · exact ⟨y, Or.inr (Or.inl rfl), rfl⟩
    · exact ⟨z, Or.inr (Or.inr he), rfl⟩

/-- Under the induced trace hypothesis, the support map preserves and
reflects the ternary edge relation. -/
theorem supportPoint_edge_iff (hc : ∀ i, M.Closed (C i))
    (hr : M.IntersectionRepresentation C) (ht : PairTrace C B hB) (x y z : α) :
    FamilyPoint.Edge (supportPoint C B hB x) (supportPoint C B hB y)
      (supportPoint C B hB z) ↔ M.edge x y z := by
  have hi := M.supportPoint_injective C B hB hc hr
  constructor
  · intro h
    have hz : FamilyPoint.Covered (supportPoint C B hB x) (supportPoint C B hB y)
        (supportPoint C B hB z) := (h.2.1 _).2 (Or.inr (Or.inr rfl))
    have hp := (M.support_subset_pair_iff C hc hr x y z).1 hz
    rcases hp with rfl | rfl | he
    · exact False.elim (h.1.2.2 rfl)
    · exact False.elim (h.1.2.1 rfl)
    · exact he
  · intro he
    obtain ⟨hxy, hyz, hzx⟩ := M.distinct he
    exact ⟨⟨fun h => hxy (hi h), fun h => hyz (hi h), fun h => hzx (hi h)⟩,
      M.coverThree_of_edge C B hB hc hr ht he,
      M.coverThree_of_edge C B hB hc hr ht (M.rotate he),
      M.coverThree_of_edge C B hB hc hr ht (M.rotate (M.rotate he))⟩

/-- The image of the support map is closed under the three-cover test. -/
theorem supportPoint_image_closed (ht : PairTrace C B hB) :
    (FamilyPoint.system B).Closed (fun W => ∃ x, W = supportPoint C B hB x) := by
  intro X Y Z h hX hY
  obtain ⟨x, rfl⟩ := hX
  obtain ⟨y, rfl⟩ := hY
  exact ht x y Z ((h.2.1 Z).2 (Or.inr (Or.inr rfl)))

end System
end SteinerEPPA
