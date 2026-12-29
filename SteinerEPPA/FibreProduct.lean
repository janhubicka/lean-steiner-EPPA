import SteinerEPPA.CodeAction

namespace SteinerEPPA.System

variable {α : Type u} (S : System α)

/-- The ternary relation of the associated Steiner quasigroup, including
the idempotent triples. -/
def FullTriple (a b c : α) : Prop := (a = b ∧ b = c) ∨ S.edge a b c

theorem full_refl (a : α) : S.FullTriple a a a := Or.inl ⟨rfl,rfl⟩

theorem full_swap {a b c : α} (h : S.FullTriple a b c) : S.FullTriple b a c := by
  rcases h with ⟨rfl,rfl⟩ | he
  · exact S.full_refl _
  · exact Or.inr (S.swap he)

theorem full_rotate {a b c : α} (h : S.FullTriple a b c) : S.FullTriple b c a := by
  rcases h with ⟨rfl,rfl⟩ | he
  · exact S.full_refl _
  · exact Or.inr (S.rotate he)

theorem full_unique {a b c d : α} (h : S.FullTriple a b c) (h' : S.FullTriple a b d) : c = d := by
  rcases h with ⟨rfl,rfl⟩ | he <;> rcases h' with ⟨h₁,h₂⟩ | he'
  · exact h₂
  · exact False.elim ((S.distinct he').1 rfl)
  · exact False.elim ((S.distinct he).1 h₁)
  · exact S.unique he he'

theorem full_complete (hS : S.Complete) (a b : α) : ∃ c, S.FullTriple a b c := by
  classical
  by_cases h : a = b
  · exact ⟨a,Or.inl ⟨h,h.symm⟩⟩
  · obtain ⟨c,hc⟩ := hS a b h
    exact ⟨c,Or.inr hc⟩

theorem full_left_eq {a b c : α} (h : S.FullTriple a b c) (hab : a = b) : c = a := by
  subst b
  exact S.full_unique h (S.full_refl a)

end SteinerEPPA.System

namespace SteinerEPPA.FibreProduct

variable {α : Type u} {β : Type v}

/-- A permutation of each fibre of each projected triple. The choice depends
only on the unordered projection, so any reordering of the triple uses
the same three fibre permutations. -/
structure Twist (α : Type u) (β : Type v) where
  perm : α → α → α → α → Permutation β
  swap : ∀ a b c x, perm a b c x = perm b a c x
  rotate : ∀ a b c x, perm a b c x = perm b c a x

variable (S : System α) (T : System β) (W : Twist α β)

def full (x y z : α × β) : Prop :=
  S.FullTriple x.1 y.1 z.1 ∧
  T.FullTriple ((W.perm x.1 y.1 z.1 x.1).forward x.2)
    ((W.perm x.1 y.1 z.1 y.1).forward y.2)
    ((W.perm x.1 y.1 z.1 z.1).forward z.2)

theorem full_swap {x y z : α × β} (h : full S T W x y z) : full S T W y x z := by
  refine ⟨S.full_swap h.1,?_⟩
  have H := T.full_swap h.2
  simpa only [W.swap x.1 y.1 z.1] using H

theorem full_rotate {x y z : α × β} (h : full S T W x y z) : full S T W y z x := by
  refine ⟨S.full_rotate h.1,?_⟩
  have H := T.full_rotate h.2
  simpa only [W.rotate x.1 y.1 z.1] using H

theorem full_unique {x y z w : α × β} (h : full S T W x y z) (h' : full S T W x y w) : z = w := by
  have hz : z.1 = w.1 := S.full_unique h.1 h'.1
  apply Prod.ext hz
  cases z with
  | mk z₁ z₂ =>
    cases w with
    | mk w₁ w₂ =>
      change z₁ = w₁ at hz
      subst w₁
      exact (W.perm x.1 y.1 z₁ z₁).forward_injective (T.full_unique h.2 h'.2)

theorem full_refl (x : α × β) : full S T W x x x :=
  ⟨S.full_refl _,T.full_refl _⟩

theorem full_left_eq {x y z : α × β} (h : full S T W x y z) (he : x = y) : z = x := by
  subst y
  exact full_unique S T W h (full_refl S T W x)

/-- Interchanging whole fibres over projected triples gives a partial
Steiner system, because each fixed projection uses its own bijections. -/
def system : System (α × β) where
  edge x y z := x ≠ y ∧ full S T W x y z
  distinct := by
    intro x y z ⟨hxy,h⟩
    refine ⟨hxy,?_,?_⟩
    · intro he
      exact hxy (full_left_eq S T W (full_rotate S T W h) he)
    · intro he
      have H : y = z := full_left_eq S T W (full_rotate S T W (full_rotate S T W h)) he
      exact hxy (H.trans he).symm
  swap := by
    intro x y z ⟨hxy,h⟩
    exact ⟨hxy.symm,full_swap S T W h⟩
  rotate := by
    intro x y z ⟨hxy,h⟩
    refine ⟨?_,full_rotate S T W h⟩
    intro he
    exact hxy (full_left_eq S T W (full_rotate S T W h) he)
  unique := by
    intro x y z w h h'
    exact full_unique S T W h.2 h'.2

/-- Each pair is still covered exactly once. First find its projected third
point and then undo the chosen permutation in the third fibre. -/
theorem interchanges_complete (hS : S.Complete) (hT : T.Complete) :
    (system S T W).Complete := by
  intro x y hxy
  obtain ⟨c,hc⟩ := S.full_complete hS x.1 y.1
  let p := W.perm x.1 y.1 c
  obtain ⟨w,hw⟩ := T.full_complete hT ((p x.1).forward x.2) ((p y.1).forward y.2)
  refine ⟨(c,(p c).backward w),hxy,hc,?_⟩
  change T.FullTriple ((p x.1).forward x.2) ((p y.1).forward y.2) ((p c).forward ((p c).backward w))
  rwa [(p c).rightInv]

/-- Equivariance of an arbitrary family of projectionwise interchanges. -/
theorem map_edge {f : Permutation α} {g : Permutation β}
    (hf : ∀ a b c, S.FullTriple (f.forward a) (f.forward b) (f.forward c) ↔ S.FullTriple a b c)
    (hg : ∀ a b c, T.FullTriple (g.forward a) (g.forward b) (g.forward c) ↔ T.FullTriple a b c)
    (hW : ∀ a b c x v,
      (W.perm (f.forward a) (f.forward b) (f.forward c) (f.forward x)).forward (g.forward v) =
        g.forward ((W.perm a b c x).forward v))
    (x y z : α × β) :
    (system S T W).edge (f.forward x.1,g.forward x.2) (f.forward y.1,g.forward y.2)
      (f.forward z.1,g.forward z.2) ↔ (system S T W).edge x y z := by
  change ((f.forward x.1,g.forward x.2) ≠ (f.forward y.1,g.forward y.2) ∧
    (S.FullTriple (f.forward x.1) (f.forward y.1) (f.forward z.1) ∧ _)) ↔ _
  have he : (f.forward x.1,g.forward x.2) ≠ (f.forward y.1,g.forward y.2) ↔ x ≠ y := by
    constructor
    · intro h h'; subst y; exact h rfl
    · intro h h'
      exact h (Prod.ext (f.forward_injective (congrArg Prod.fst h')) (g.forward_injective (congrArg Prod.snd h')))
  change (_ ∧ (_ ∧ T.FullTriple
    ((W.perm (f.forward x.1) (f.forward y.1) (f.forward z.1) (f.forward x.1)).forward (g.forward x.2))
    ((W.perm (f.forward x.1) (f.forward y.1) (f.forward z.1) (f.forward y.1)).forward (g.forward y.2))
    ((W.perm (f.forward x.1) (f.forward y.1) (f.forward z.1) (f.forward z.1)).forward (g.forward z.2)))) ↔ _
  rw [he,hf,hW,hW,hW,hg]
  rfl

end SteinerEPPA.FibreProduct

namespace SteinerEPPA.Permutation

variable {α : Type u}

/-- The transposition of two points (identity if they agree). -/
noncomputable def exchangeFun (a b x : α) : α := by
  classical
  exact if x = a then b else if x = b then a else x

theorem exchange_left (a b : α) : exchangeFun a b a = b := by
  classical
  simp [exchangeFun]

theorem exchange_right (a b : α) : exchangeFun a b b = a := by
  classical
  by_cases h : b = a <;> simp [exchangeFun,h]

theorem exchange_other (a b x : α) (ha : x ≠ a) (hb : x ≠ b) : exchangeFun a b x = x := by
  classical
  simp [exchangeFun,ha,hb]

theorem exchange_involutive (a b x : α) : exchangeFun a b (exchangeFun a b x) = x := by
  classical
  by_cases ha : x = a
  · subst x
    rw [exchange_left,exchange_right]
  · by_cases hb : x = b
    · subst x
      rw [exchange_right,exchange_left]
    · rw [exchange_other a b x ha hb,exchange_other a b x ha hb]

noncomputable def exchange (a b : α) : Permutation α :=
  ⟨exchangeFun a b,exchangeFun a b,exchange_involutive a b,exchange_involutive a b⟩

theorem exchange_same (a x : α) : exchangeFun a a x = x := by
  classical
  by_cases h : x = a
  · subst x; exact exchange_left a a
  · exact exchange_other a a x h h

theorem exchange_natural (p : Permutation α) (a b x : α) :
    exchangeFun (p.forward a) (p.forward b) (p.forward x) =
      p.forward (exchangeFun a b x) := by
  classical
  by_cases ha : x = a
  · subst x
    rw [exchange_left,exchange_left]
  · by_cases hb : x = b
    · subst x
      rw [exchange_right,exchange_right]
    · rw [exchange_other a b x ha hb,
        exchange_other _ _ _ (fun h => ha (p.forward_injective h)) (fun h => hb (p.forward_injective h))]

end SteinerEPPA.Permutation
