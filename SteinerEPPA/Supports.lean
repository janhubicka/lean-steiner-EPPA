import SteinerEPPA.Basic

namespace SteinerEPPA
namespace System

variable {α : Type u} {ι : Type v} (M : System α)

/-- The closed-set list, with repetitions represented by the index type. -/
def support (C : ι → Subset α) (x : α) : Subset ι := fun i => ¬ C i x

def unionSupports (C : ι → Subset α) (S : Subset α) : Subset ι :=
  fun i => ∃ x, S x ∧ support C x i

/-- Every closed subset is an intersection of members of the indexed list. -/
def IntersectionRepresentation (C : ι → Subset α) : Prop :=
  ∀ D, M.Closed D → ∃ K : Subset ι, ∀ x, D x ↔ ∀ i, K i → C i x

/-- Equation (2) in the manuscript. No count-balancing hypothesis is needed. -/
theorem support_subset_iff_closure (C : ι → Subset α)
    (hc : ∀ i, M.Closed (C i)) (hr : M.IntersectionRepresentation C)
    (S : Subset α) (y : α) :
    Included (support C y) (unionSupports C S) ↔ M.closure S y := by
  classical
  constructor
  · intro h D hD hSD
    obtain ⟨K, hK⟩ := hr D hD
    apply (hK y).2
    intro i hi
    apply Classical.byContradiction
    intro hn
    obtain ⟨x, hx, hxc⟩ := h hn
    exact hxc ((hK x).1 (hSD hx) i hi)
  · intro hy i hi
    apply Classical.byContradiction
    intro hn
    have hs : Included S (C i) := by
      intro x hx
      apply Classical.byContradiction
      intro hnx
      exact hn ⟨x, hx, hnx⟩
    exact hi (hy (C i) (hc i) hs)

theorem support_nonempty (C : ι → Subset α)
    (hc : ∀ i, M.Closed (C i)) (hr : M.IntersectionRepresentation C) (x : α) :
    ∃ i, support C x i := by
  classical
  apply Classical.byContradiction
  intro h
  have hsub : Included (support C x) (unionSupports C (fun _ => False)) := by
    intro i hi
    exact False.elim (h ⟨i, hi⟩)
  have hx := (M.support_subset_iff_closure C hc hr _ x).1 hsub
  exact hx _ M.empty_closed (by intro a ha; exact ha)

theorem support_injective (C : ι → Subset α)
    (hc : ∀ i, M.Closed (C i)) (hr : M.IntersectionRepresentation C) :
    Function.Injective (support C) := by
  intro x y heq
  have hsub : Included (support C x) (unionSupports C (fun z => z = y)) := by
    intro i hi
    exact ⟨y, rfl, heq ▸ hi⟩
  have hx := (M.support_subset_iff_closure C hc hr _ x).1 hsub
  exact hx _ (M.singleton_closed y) (by intro a ha; exact ha)

/-- The two-support union is the support union of the corresponding pair. -/
theorem unionSupports_pair (C : ι → Subset α) (x y : α) :
    unionSupports C (fun z => z = x ∨ z = y) = Union (support C x) (support C y) := by
  funext i
  apply propext
  constructor
  · rintro ⟨z, rfl | rfl, hz⟩
    · exact Or.inl hz
    · exact Or.inr hz
  · rintro (hx | hy)
    · exact ⟨x, Or.inl rfl, hx⟩
    · exact ⟨y, Or.inr rfl, hy⟩

theorem support_subset_pair_iff (C : ι → Subset α)
    (hc : ∀ i, M.Closed (C i)) (hr : M.IntersectionRepresentation C)
    (x y z : α) :
    Included (support C z) (Union (support C x) (support C y)) ↔ M.pairHull x y z := by
  rw [← unionSupports_pair C x y, M.support_subset_iff_closure C hc hr, M.closure_pair]

end System
end SteinerEPPA
