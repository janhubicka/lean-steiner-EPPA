import SteinerEPPA.Family
import SteinerEPPA.UniformEPPA

namespace SteinerEPPA.FamilyPoint

variable {ι : Type u} {B : Subset (Subset ι)}

open Parity

/-- A permutation preserving the uniform family acts on the members of it. -/
def perm (p : Permutation ι) (hp : ∀ X, B (image p.forward X) ↔ B X) :
    Permutation (FamilyPoint B) where
  forward := fun X => ⟨image p.forward X.val, (hp _).2 X.property⟩
  backward := fun X => ⟨image p.backward X.val, (hp _).1 (by
    have h := image_inverse p.symm X.val
    change image p.forward (image p.backward X.val) = X.val at h
    rw [h]; exact X.property)⟩
  leftInv := fun X => Subtype.ext (image_inverse p X.val)
  rightInv := fun X => Subtype.ext (image_inverse p.symm X.val)

theorem covered_perm (p : Permutation ι) (hp : ∀ X, B (image p.forward X) ↔ B X)
    (X Y W : FamilyPoint B) :
    Covered ((perm p hp).forward X) ((perm p hp).forward Y) ((perm p hp).forward W) ↔
      Covered X Y W := by
  constructor
  · intro h i hi
    have H := h (show image p.forward W.val (p.forward i) from ⟨i, hi, rfl⟩)
    rcases H with ⟨j, hj, he⟩ | ⟨j, hj, he⟩
    · exact Or.inl (p.forward_injective he ▸ hj)
    · exact Or.inr (p.forward_injective he ▸ hj)
  · intro h i hi
    obtain ⟨j, hj, rfl⟩ := hi
    rcases h hj with hx | hy
    · exact Or.inl ⟨j, hx, rfl⟩
    · exact Or.inr ⟨j, hy, rfl⟩

theorem coverThree_perm (p : Permutation ι) (hp : ∀ X, B (image p.forward X) ↔ B X)
    (X Y Z : FamilyPoint B) :
    CoverThree ((perm p hp).forward X) ((perm p hp).forward Y) ((perm p hp).forward Z) ↔
      CoverThree X Y Z := by
  let s := perm p hp
  constructor
  · intro h W
    have H := h (s.forward W)
    rw [covered_perm] at H
    constructor
    · intro hw
      rcases H.1 hw with he | he | he
      · exact Or.inl (s.forward_injective he)
      · exact Or.inr (Or.inl (s.forward_injective he))
      · exact Or.inr (Or.inr (s.forward_injective he))
    · intro hw
      apply H.2
      rcases hw with he | he | he
      · exact Or.inl (congrArg s.forward he)
      · exact Or.inr (Or.inl (congrArg s.forward he))
      · exact Or.inr (Or.inr (congrArg s.forward he))
  · intro h W
    let V := s.backward W
    have he : s.forward V = W := s.rightInv W
    rw [← he, covered_perm, h V]
    constructor
    · intro hw
      rcases hw with he | he | he
      · exact Or.inl (congrArg s.forward he)
      · exact Or.inr (Or.inl (congrArg s.forward he))
      · exact Or.inr (Or.inr (congrArg s.forward he))
    · intro hw
      rcases hw with h | h | h
      · exact Or.inl (s.forward_injective h)
      · exact Or.inr (Or.inl (s.forward_injective h))
      · exact Or.inr (Or.inr (s.forward_injective h))

theorem perm_edge_iff (p : Permutation ι) (hp : ∀ X, B (image p.forward X) ↔ B X)
    (X Y Z : FamilyPoint B) :
    Edge ((perm p hp).forward X) ((perm p hp).forward Y) ((perm p hp).forward Z) ↔
      Edge X Y Z := by
  unfold Edge
  rw [coverThree_perm, coverThree_perm, coverThree_perm]
  have h (A C : FamilyPoint B) : (perm p hp).forward A ≠ (perm p hp).forward C ↔ A ≠ C := by
    constructor
    · intro hne he; exact hne (congrArg (perm p hp).forward he)
    · intro hne he; exact hne ((perm p hp).forward_injective he)
  simp only [h]

theorem perm_comp_forward (p q r : Permutation ι)
    (hp : ∀ X, B (image p.forward X) ↔ B X)
    (hq : ∀ X, B (image q.forward X) ↔ B X)
    (hr : ∀ X, B (image r.forward X) ↔ B X)
    (h : ∀ i, r.forward i = q.forward (p.forward i)) (X : FamilyPoint B) :
    (perm r hr).forward X = (perm q hq).forward ((perm p hp).forward X) := by
  apply Subtype.ext
  change image r.forward X.val = image q.forward (image p.forward X.val)
  rw [← image_comp]
  exact congrArg (fun f => image f X.val) (funext h)

/-- A family of subsets of a finite type is finite. -/
noncomputable def enum (ground : List ι) (B : Subset (Subset ι)) : List (FamilyPoint B) := by
  classical
  exact (FiniteSets.enumBool ground).filterMap (fun f =>
    if h : B (fun i => f i = true) then some ⟨_, h⟩ else none)

theorem enum_complete (ground : List ι) (hAll : ∀ i, i ∈ ground) (W : FamilyPoint B) :
    W ∈ enum ground B := by
  classical
  let f : ι → Bool := fun i => decide (W.val i)
  have he : (fun i => f i = true) = W.val := by funext i; simp [f]
  unfold enum
  apply List.mem_filterMap.mpr
  refine ⟨f, FiniteSets.enumBool_complete ground hAll f, ?_⟩
  have hw : B (fun i => f i = true) := he ▸ W.property
  simp only [hw, dite_true]
  exact congrArg some (Subtype.ext he)

end SteinerEPPA.FamilyPoint
