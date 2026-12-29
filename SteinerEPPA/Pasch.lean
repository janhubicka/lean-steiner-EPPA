import SteinerEPPA.Completion

namespace SteinerEPPA.Pasch

/-- The six positions are a,b,c,a+b,a+c,b+c. -/
def triple (a b c i j k : Fin 6) : Prop :=
  (i ≠ j ∧ j ≠ k ∧ k ≠ i) ∧
  (i = a ∨ i = b ∨ i = c) ∧ (j = a ∨ j = b ∨ j = c) ∧
  (k = a ∨ k = b ∨ k = c)

instance (a b c i j k : Fin 6) : Decidable (triple a b c i j k) :=
  inferInstanceAs (Decidable ((i ≠ j ∧ j ≠ k ∧ k ≠ i) ∧
  (i = a ∨ i = b ∨ i = c) ∧ (j = a ∨ j = b ∨ j = c) ∧
  (k = a ∨ k = b ∨ k = c)))

def old (i j k : Fin 6) : Prop :=
  triple 0 1 3 i j k ∨ triple 0 2 4 i j k ∨ triple 1 2 5 i j k ∨ triple 3 4 5 i j k

def new (i j k : Fin 6) : Prop :=
  triple 0 1 2 i j k ∨ triple 0 3 4 i j k ∨ triple 1 3 5 i j k ∨ triple 2 4 5 i j k

instance (i j k : Fin 6) : Decidable (old i j k) := inferInstanceAs (Decidable
  (triple 0 1 3 i j k ∨ triple 0 2 4 i j k ∨ triple 1 2 5 i j k ∨ triple 3 4 5 i j k))
instance (i j k : Fin 6) : Decidable (new i j k) := inferInstanceAs (Decidable
  (triple 0 1 2 i j k ∨ triple 0 3 4 i j k ∨ triple 1 3 5 i j k ∨ triple 2 4 5 i j k))

theorem old_distinct : ∀ i j k, old i j k → i ≠ j ∧ j ≠ k ∧ k ≠ i := by decide
theorem old_swap : ∀ i j k, old i j k → old j i k := by decide
theorem old_rotate : ∀ i j k, old i j k → old j k i := by decide
theorem new_distinct : ∀ i j k, new i j k → i ≠ j ∧ j ≠ k ∧ k ≠ i := by decide
theorem new_swap : ∀ i j k, new i j k → new j i k := by decide
theorem new_rotate : ∀ i j k, new i j k → new j k i := by decide
theorem new_unique : ∀ i j k l, new i j k → new i j l → k = l := by decide
theorem pair_coverage : ∀ i j, (∃ k, old i j k) ↔ (∃ k, new i j k) := by decide

variable {β : Type u} (N : System β)

/-- An injectively labelled occurrence of the old side of a Pasch trade. -/
structure Block where
  point : Fin 6 → β
  injective : Function.Injective point
  old_edge : ∀ i j k, old i j k → N.edge (point i) (point j) (point k)

namespace Block

variable {N}

def Lift (b : Block N) (R : Fin 6 → Fin 6 → Fin 6 → Prop) (x y z : β) : Prop :=
  ∃ i j k, R i j k ∧ b.point i = x ∧ b.point j = y ∧ b.point k = z

theorem lift_swap (b : Block N) (R : Fin 6 → Fin 6 → Fin 6 → Prop)
    (h : ∀ i j k, R i j k → R j i k) {x y z : β} :
    b.Lift R x y z → b.Lift R y x z := by
  rintro ⟨i,j,k,he,hi,hj,hk⟩
  exact ⟨j,i,k,h i j k he,hj,hi,hk⟩

theorem lift_rotate (b : Block N) (R : Fin 6 → Fin 6 → Fin 6 → Prop)
    (h : ∀ i j k, R i j k → R j k i) {x y z : β} :
    b.Lift R x y z → b.Lift R y z x := by
  rintro ⟨i,j,k,he,hi,hj,hk⟩
  exact ⟨j,k,i,h i j k he,hj,hk,hi⟩

theorem lift_distinct (b : Block N) (R : Fin 6 → Fin 6 → Fin 6 → Prop)
    (h : ∀ i j k, R i j k → i ≠ j ∧ j ≠ k ∧ k ≠ i) {x y z : β} :
    b.Lift R x y z → x ≠ y ∧ y ≠ z ∧ z ≠ x := by
  rintro ⟨i,j,k,he,rfl,rfl,rfl⟩
  obtain ⟨hij,hjk,hki⟩ := h i j k he
  exact ⟨fun h => hij (b.injective h), fun h => hjk (b.injective h), fun h => hki (b.injective h)⟩

theorem lift_old_edge (b : Block N) {x y z : β} : b.Lift old x y z → N.edge x y z := by
  rintro ⟨i,j,k,he,rfl,rfl,rfl⟩
  exact b.old_edge i j k he

theorem lift_pair_coverage (b : Block N) (x y : β) :
    (∃ z, b.Lift old x y z) ↔ (∃ z, b.Lift new x y z) := by
  constructor
  · rintro ⟨z,i,j,k,he,hi,hj,hk⟩
    obtain ⟨l,hl⟩ := (pair_coverage i j).1 ⟨k,he⟩
    exact ⟨b.point l,i,j,l,hl,hi,hj,rfl⟩
  · rintro ⟨z,i,j,k,he,hi,hj,hk⟩
    obtain ⟨l,hl⟩ := (pair_coverage i j).2 ⟨k,he⟩
    exact ⟨b.point l,i,j,l,hl,hi,hj,rfl⟩

theorem lift_new_unique (b : Block N) {x y z w : β} :
    b.Lift new x y z → b.Lift new x y w → z = w := by
  rintro ⟨i,j,k,he,rfl,rfl,rfl⟩ ⟨i',j',l,he',hi,hj,rfl⟩
  have hi' := b.injective hi
  have hj' := b.injective hj
  subst i'; subst j'
  exact congrArg b.point (new_unique i j k l he he')

end Block

/-- A family of trades whose new sides agree on any shared covered pair. -/
def Compatible (K : Subset (Block N)) : Prop :=
  ∀ b c, K b → K c → ∀ x y z w,
    b.Lift new x y z → c.Lift new x y w → z = w

def removed (K : Subset (Block N)) (x y z : β) : Prop :=
  ∃ b, K b ∧ b.Lift old x y z

def inserted (K : Subset (Block N)) (x y z : β) : Prop :=
  ∃ b, K b ∧ b.Lift new x y z

def switchedEdge (K : Subset (Block N)) (x y z : β) : Prop :=
  (N.edge x y z ∧ ¬ removed N K x y z) ∨ inserted N K x y z

/-- Simultaneous Pasch switches preserve the partial Steiner property. -/
def switch (K : Subset (Block N)) (hK : Compatible N K) : System β where
  edge := switchedEdge N K
  distinct := by
    intro x y z h
    rcases h with ⟨he,_⟩ | ⟨b,_,he⟩
    · exact N.distinct he
    · exact b.lift_distinct new new_distinct he
  swap := by
    intro x y z h
    rcases h with ⟨he,hr⟩ | ⟨b,hb,he⟩
    · refine Or.inl ⟨N.swap he, ?_⟩
      rintro ⟨b,hb,hb'⟩
      exact hr ⟨b,hb,b.lift_swap old old_swap hb'⟩
    · exact Or.inr ⟨b,hb,b.lift_swap new new_swap he⟩
  rotate := by
    intro x y z h
    rcases h with ⟨he,hr⟩ | ⟨b,hb,he⟩
    · refine Or.inl ⟨N.rotate he, ?_⟩
      rintro ⟨b,hb,hb'⟩
      exact hr ⟨b,hb,b.lift_rotate old old_rotate (b.lift_rotate old old_rotate hb')⟩
    · exact Or.inr ⟨b,hb,b.lift_rotate new new_rotate he⟩
  unique := by
    intro x y z w h h'
    rcases h with ⟨he,hr⟩ | ⟨b,hb,he⟩ <;> rcases h' with ⟨he',hr'⟩ | ⟨c,hc,he'⟩
    · exact N.unique he he'
    · obtain ⟨v,hv⟩ := (c.lift_pair_coverage x y).2 ⟨w,he'⟩
      have hh := N.unique he (c.lift_old_edge hv)
      exact False.elim (hr ⟨c,hc,hh.symm ▸ hv⟩)
    · obtain ⟨v,hv⟩ := (b.lift_pair_coverage x y).2 ⟨z,he⟩
      have hh := N.unique he' (b.lift_old_edge hv)
      exact False.elim (hr' ⟨b,hb,hh.symm ▸ hv⟩)
    · exact hK b c hb hc x y z w he he'

theorem switch_complete (K : Subset (Block N)) (hK : Compatible N K) (hN : N.Complete) :
    (switch N K hK).Complete := by
  classical
  intro x y hxy
  obtain ⟨z,hz⟩ := hN x y hxy
  by_cases h : removed N K x y z
  · obtain ⟨b,hb,he⟩ := h
    obtain ⟨w,hw⟩ := (b.lift_pair_coverage x y).1 ⟨z,he⟩
    exact ⟨w,Or.inr ⟨b,hb,hw⟩⟩
  · exact ⟨z,Or.inl ⟨hz,h⟩⟩

end SteinerEPPA.Pasch
