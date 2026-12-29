import Std

/-! Native predicate presentation of partial Steiner triple systems.
The elementary results do not require finiteness; finiteness will enter
when constructing the list of closed sets and the ordinary EPPA witness. -/
namespace SteinerEPPA

abbrev Subset (α : Type u) := α → Prop

def Included (X Y : Subset α) : Prop := ∀ ⦃x⦄, X x → Y x

def Union (X Y : Subset α) : Subset α := fun x => X x ∨ Y x

structure System (α : Type u) where
  edge : α → α → α → Prop
  distinct : ∀ {a b c}, edge a b c → a ≠ b ∧ b ≠ c ∧ c ≠ a
  swap : ∀ {a b c}, edge a b c → edge b a c
  rotate : ∀ {a b c}, edge a b c → edge b c a
  unique : ∀ {a b c d}, edge a b c → edge a b d → c = d

namespace System

variable {α : Type u} (M : System α)

def Closed (D : Subset α) : Prop :=
  ∀ ⦃a b c⦄, M.edge a b c → D a → D b → D c

def closure (S : Subset α) : Subset α :=
  fun y => ∀ D, M.Closed D → Included S D → D y

theorem subset_closure (S : Subset α) : Included S (M.closure S) := by
  intro x hx D _ hSD
  exact hSD hx

theorem closure_closed (S : Subset α) : M.Closed (M.closure S) := by
  intro a b c he ha hb D hD hSD
  exact hD he (ha D hD hSD) (hb D hD hSD)

theorem closure_eq_of_closed {S : Subset α} (hS : M.Closed S) : M.closure S = S := by
  funext x
  apply propext
  constructor
  · intro hx
    exact hx S hS (by intro a ha; exact ha)
  · intro hx; exact M.subset_closure S hx

theorem empty_closed : M.Closed (fun _ => False) := by
  intro a b c _ h _
  exact h

theorem singleton_closed (x : α) : M.Closed (fun y => y = x) := by
  intro a b c e ha hb
  exact False.elim ((M.distinct e).1 (ha.trans hb.symm))

theorem reverse {a b c : α} (h : M.edge a b c) : M.edge a c b :=
  M.rotate (M.swap h)

/-- The union of the pair and its possible third point. -/
def pairHull (x y : α) : Subset α := fun z => z = x ∨ z = y ∨ M.edge x y z

theorem pairHull_closed (x y : α) : M.Closed (M.pairHull x y) := by
  intro a b c e ha hb
  rcases ha with rfl | rfl | ha <;> rcases hb with rfl | rfl | hb
  · exact False.elim ((M.distinct e).1 rfl)
  · exact Or.inr (Or.inr e)
  · exact Or.inr (Or.inl (M.unique e (M.reverse hb)))
  · exact Or.inr (Or.inr (M.swap e))
  · exact False.elim ((M.distinct e).1 rfl)
  · exact Or.inl (M.unique e (M.rotate hb))
  · exact Or.inr (Or.inl (M.unique (M.swap e) (M.reverse ha)))
  · exact Or.inl (M.unique (M.swap e) (M.rotate ha))
  · exact False.elim ((M.distinct e).1 (M.unique ha hb))

theorem closure_pair (x y : α) :
    M.closure (fun z => z = x ∨ z = y) = M.pairHull x y := by
  funext z
  apply propext
  constructor
  · intro hz
    exact hz _ (M.pairHull_closed x y) (by intro w hw; exact hw.elim Or.inl (fun h => Or.inr (Or.inl h)))
  · intro hz D hD hxy
    rcases hz with rfl | rfl | he
    · exact hxy (Or.inl rfl)
    · exact hxy (Or.inr rfl)
    · exact hD he (hxy (Or.inl rfl)) (hxy (Or.inr rfl))

end System
end SteinerEPPA
