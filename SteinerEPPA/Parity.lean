import Std

/-! Boolean parity calculation for the ordinary uniform hypergraph witness.
The candidate type K is equipped with its incidence function. The finite
coordinate enumeration has no repetitions. -/
namespace SteinerEPPA.Parity

variable {α : Type u} {κ : Type v}

def xorSum (f : α → Bool) : List α → Bool
  | [] => false
  | x :: xs => f x ^^ xorSum f xs

theorem xorSum_congr (L : List α) (f g : α → Bool) (h : ∀ x ∈ L, f x = g x) :
    xorSum f L = xorSum g L := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [xorSum]
    rw [h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem xorSum_zero (L : List α) : xorSum (fun _ => false) L = false := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp [xorSum, ih]

theorem xorSum_xor (L : List α) (f g : α → Bool) :
    xorSum (fun x => f x ^^ g x) L = (xorSum f L ^^ xorSum g L) := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [xorSum, ih]
    cases f x <;> cases g x <;> cases xorSum f xs <;> cases xorSum g xs <;> decide

theorem xorSum_perm (f : α → Bool) {L L' : List α} (hp : L.Perm L') :
    xorSum f L = xorSum f L' := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp [xorSum, ih]
  | swap x y xs => simp only [xorSum]; exact Bool.xor_left_comm (f y) (f x) (xorSum f xs)
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem xorSum_map {β : Type w} (L : List α) (f : β → Bool) (g : α → β) :
    xorSum f (L.map g) = xorSum (f ∘ g) L := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp [xorSum, ih, Function.comp_def]

theorem xorSum_indicator [DecidableEq α] (L : List α) (x : α) (hn : L.Nodup) :
    xorSum (fun y => decide (y = x)) L = decide (x ∈ L) := by
  induction L with
  | nil => rfl
  | cons y ys ih =>
    obtain ⟨hny, hnys⟩ := List.nodup_cons.mp hn
    rw [xorSum, ih hnys]
    by_cases h : y = x
    · subst y
      simp [hny]
    · have h' : x ≠ y := fun he => h he.symm
      simp [h, h', List.mem_cons]

variable (member : α → κ → Bool)

/-- The list of points of a candidate, in the chosen ground order. -/
def points (ground : List α) (T : κ) : List α := ground.filter (fun i => member i T)

def Bad (E : κ → Bool) (P : α → Bool) (T : κ) : Prop :=
    E T = true ∧ ∃ i, member i T = true ∧ P i = false

/-- Indicator of the edges of the original induced subhypergraph. -/
noncomputable def restricted (E : κ → Bool) (P : α → Bool) (T : κ) : Bool := by
  classical
  exact E T && decide (∀ i, member i T = true → P i = true)

/-- For every removed edge choose exactly one point outside P. -/
noncomputable def flipBit (E : κ → Bool) (P : α → Bool) (T : κ) (i : α) : Bool := by
  classical
  exact if h : Bad member E P T then decide (i = Classical.choose h.2) else false

theorem flipBit_nonmember (E : κ → Bool) (P : α → Bool) (T : κ) (i : α)
    (hi : member i T = false) : flipBit member E P T i = false := by
  classical
  unfold flipBit
  split
  · rename_i h
    have hp := (Classical.choose_spec h.2).1
    have hn : i ≠ Classical.choose h.2 := by
      intro he
      rw [← he, hi] at hp
      contradiction
    simp [hn]
  · rfl

theorem flipBit_fixed (E : κ → Bool) (P : α → Bool) (T : κ) (i : α)
    (hi : P i = true) : flipBit member E P T i = false := by
  classical
  unfold flipBit
  split
  · rename_i h
    have hp := (Classical.choose_spec h.2).2
    have hn : i ≠ Classical.choose h.2 := by
      intro he
      rw [← he, hi] at hp
      contradiction
    simp [hn]
  · rfl

/-- The exact one-bit correction for each removed edge. -/
theorem xorSum_flipBit (ground : List α) (hn : ground.Nodup) (hAll : ∀ i, i ∈ ground)
    (E : κ → Bool) (P : α → Bool) (T : κ) :
    xorSum (flipBit member E P T) (points member ground T) =
      (E T ^^ restricted member E P T) := by
  classical
  by_cases h : Bad member E P T
  · let i := Classical.choose h.2
    have hi := Classical.choose_spec h.2
    have hm : i ∈ points member ground T := List.mem_filter.mpr ⟨hAll i, hi.1⟩
    have hp : (points member ground T).Nodup := List.Pairwise.filter _ hn
    have hb : (flipBit member E P T) = (fun j => decide (j = i)) := by
      funext j
      simp [flipBit, h, i]
    have hr : ¬ ∀ j, member j T = true → P j = true := by
      intro ht
      have H := ht i hi.1
      rw [hi.2] at H
      contradiction
    rw [hb, xorSum_indicator _ _ hp]
    simp [hm, restricted, h.1, hr]
  · have hb : (flipBit member E P T) = (fun _ => false) := by
      funext j
      simp [flipBit, h]
    rw [hb, xorSum_zero]
    cases he : E T with
    | false => simp [restricted, he]
    | true =>
      have hr : ∀ j, member j T = true → P j = true := by
        intro j hj
        cases hP : P j with
        | false => exact False.elim (h ⟨he, j, hj, hP⟩)
        | true => rfl
      simpa [restricted, he] using hr

/-- Restricted-domain valuations, represented by extending by zero outside
that domain. This is equivalent to a function on the incident candidates. -/
abbrev Valuation (i : α) := {f : κ → Bool // ∀ T, member i T = false → f T = false}

def zeroValuation (i : α) : Valuation member i := ⟨fun _ => false, fun _ _ => rfl⟩

noncomputable def flipValuation (E : κ → Bool) (P : α → Bool) (i : α)
    (v : Valuation member i) : Valuation member i :=
  ⟨fun T => v.val T ^^ flipBit member E P T i,
    fun T h => by
      change (v.val T ^^ flipBit member E P T i) = false
      rw [v.property T h, flipBit_nonmember member E P T i h]
      rfl⟩

theorem flipValuation_involutive (E : κ → Bool) (P : α → Bool) (i : α)
    (v : Valuation member i) :
    flipValuation member E P i (flipValuation member E P i v) = v := by
  apply Subtype.ext
  funext T
  change (v.val T ^^ flipBit member E P T i ^^ flipBit member E P T i) = v.val T
  rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

theorem flipValuation_fixed (E : κ → Bool) (P : α → Bool) (i : α) (hi : P i = true)
    (v : Valuation member i) : flipValuation member E P i v = v := by
  apply Subtype.ext
  funext T
  change (v.val T ^^ flipBit member E P T i) = v.val T
  rw [flipBit_fixed member E P T i hi, Bool.xor_false]

abbrev Rows := (i : α) → Valuation member i

def edgeParity (ground : List α) (E : κ → Bool) (T : κ) (v : Rows member) : Bool :=
  E T ^^ xorSum (fun i => (v i).val T) (points member ground T)

/-- The zero valuations induce exactly the original edge family. -/
theorem edgeParity_zero (ground : List α) (E : κ → Bool) (T : κ) :
    edgeParity member ground E T (zeroValuation member) = E T := by
  simp [edgeParity, zeroValuation, xorSum_zero]

/-- The flip takes the parity test for E to that for E[P]. -/
theorem edgeParity_flip (ground : List α) (hn : ground.Nodup) (hAll : ∀ i, i ∈ ground)
    (E : κ → Bool) (P : α → Bool) (T : κ) (v : Rows member) :
    edgeParity member ground (restricted member E P) T (fun i => flipValuation member E P i (v i)) =
      edgeParity member ground E T v := by
  unfold edgeParity
  change (restricted member E P T ^^ xorSum (fun i => (v i).val T ^^ flipBit member E P T i) (points member ground T)) = _
  rw [xorSum_xor, xorSum_flipBit member ground hn hAll]
  cases restricted member E P T <;> cases E T <;> cases xorSum (fun i => (v i).val T) (points member ground T) <;> decide

end SteinerEPPA.Parity
