import Std

/-! The descending-rank list construction in Section 3, in a finite ranked
inclusion poset. A complete enumerating list supplies finiteness. -/
namespace SteinerEPPA.Balance

variable {β : Type u}

/-- Number of entries containing a given element. -/
def countAbove (R : β → β → Bool) (L : List β) (d : β) : Nat :=
  L.countP (R d)

/-- Largest current count among the elements of rank r (zero if there are none). -/
def maxCount (R : β → β → Bool) (rank : β → Nat) (L : List β) (r : Nat) : List β → Nat
  | [] => 0
  | d :: ds => max (if rank d = r then countAbove R L d else 0) (maxCount R rank L r ds)

theorem count_le_maxCount (R : β → β → Bool) (rank : β → Nat) (L all : List β)
    (r : Nat) (d : β) (hd : d ∈ all) (hr : rank d = r) :
    countAbove R L d ≤ maxCount R rank L r all := by
  induction all with
  | nil => simp at hd
  | cons x xs ih =>
    rcases List.mem_cons.mp hd with he | hm
    · subst x
      simpa only [maxCount, hr, ↓reduceIte] using (Nat.le_max_left (countAbove R L d) (maxCount R rank L r xs))
    · exact Nat.le_trans (ih hm) (Nat.le_max_right _ _)

/-- Add w(d) copies for each entry d of an enumeration. -/
def copies (w : β → Nat) : List β → List β
  | [] => []
  | x :: xs => List.replicate (w x) x ++ copies w xs

theorem countP_copies_zero (p : β → Bool) (w : β → Nat) (all : List β)
    (h : ∀ x ∈ all, p x = true → w x = 0) : (copies w all).countP p = 0 := by
  induction all with
  | nil => rfl
  | cons x xs ih =>
    rw [copies, List.countP_append, ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    cases hp : p x with
    | false => simp [List.countP_replicate, hp]
    | true => simp [h x (List.mem_cons_self ..) hp]

theorem countP_copies_single (p : β → Bool) (w : β → Nat) (all : List β)
    (d : β) (hn : all.Nodup) (hd : d ∈ all) (hp : p d = true)
    (h : ∀ x ∈ all, p x = true → x ≠ d → w x = 0) :
    (copies w all).countP p = w d := by
  induction all with
  | nil => simp at hd
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hn
    rcases List.mem_cons.mp hd with he | hm
    · subst x
      rw [copies, List.countP_append, countP_copies_zero p w xs]
      · simp [List.countP_replicate, hp]
      · intro y hy hyP
        exact h y (List.mem_cons_of_mem _ hy) hyP (fun he => hx (he ▸ hy))
    · rw [copies, List.countP_append, ih hxs hm]
      · have hne : x ≠ d := fun he => hx (he ▸ hm)
        cases hxP : p x with
        | false => simp [List.countP_replicate, hxP]
        | true => simp [h x (List.mem_cons_self ..) hxP hne]
      · intro y hy hyP hne
        exact h y (List.mem_cons_of_mem _ hy) hyP hne

/-- The paper's weight: at the current rank add just enough copies to reach
one more than the maximum; at all other ranks add none. -/
def weight (R : β → β → Bool) (rank : β → Nat) (all L : List β) (r : Nat) (d : β) : Nat :=
  if rank d = r then maxCount R rank L r all + 1 - countAbove R L d else 0

def step (R : β → β → Bool) (rank : β → Nat) (all L : List β) (r : Nat) : List β :=
  L ++ copies (weight R rank all L r) all

variable (R : β → β → Bool) (rank : β → Nat)
variable (hmono : ∀ a b, R a b = true → rank a ≤ rank b)
variable (heq : ∀ a b, R a b = true → rank a = rank b → a = b)
variable (href : ∀ a, R a a = true)

include hmono in
/-- Larger ranks are not changed by the operation. -/
theorem countAbove_step_higher (all L : List β) (r : Nat) (d : β) (hd : r < rank d) :
    countAbove R (step R rank all L r) d = countAbove R L d := by
  unfold countAbove step
  rw [List.countP_append, countP_copies_zero (R d)]
  · simp
  · intro x _ hx
    have H := hmono d x hx
    have hne : rank x ≠ r := by omega
    simp [weight, hne]

include heq href in
/-- All entries of the current rank now have exactly the desired count. -/
theorem countAbove_step_same (all L : List β) (r : Nat) (d : β)
    (hn : all.Nodup) (hd : d ∈ all) (hr : rank d = r) :
    countAbove R (step R rank all L r) d = maxCount R rank L r all + 1 := by
  unfold countAbove step
  rw [List.countP_append, countP_copies_single (R d) _ all d hn hd (href d)]
  · have H := count_le_maxCount R rank L all r d hd hr
    simp only [weight, hr, ↓reduceIte]
    unfold countAbove at H ⊢
    omega
  · intro x _ hx hne
    have hxr : rank x ≠ r := by
      intro h
      exact hne (heq d x hx (hr.trans h.symm)).symm
    simp [weight, hxr]

theorem mem_copies_of_positive (w : β → Nat) (L : List β) (d : β)
    (hd : d ∈ L) (hw : 0 < w d) : d ∈ copies w L := by
  induction L with
  | nil => simp at hd
  | cons x xs ih =>
    rcases List.mem_cons.mp hd with rfl | hm
    · exact List.mem_append_left _ (List.mem_replicate.mpr ⟨by omega, rfl⟩)
    · exact List.mem_append_right _ (ih hm)

theorem mem_step_current (all L : List β) (r : Nat) (d : β) (hd : d ∈ all)
    (hr : rank d = r) : d ∈ step R rank all L r := by
  apply List.mem_append_right
  apply mem_copies_of_positive _ _ _ hd
  have H := count_le_maxCount R rank L all r d hd hr
  simp only [weight, hr, ↓reduceIte]
  omega

/-- Process r, r-1, ..., 0, in that order. -/
def balanceDown (R : β → β → Bool) (rank : β → Nat) (all : List β) : Nat → List β → List β
  | 0, L => step R rank all L 0
  | r+1, L => balanceDown R rank all r (step R rank all L (r+1))

include hmono in
theorem countAbove_balanceDown_higher (all : List β) (r : Nat) (L : List β)
    (d : β) (hd : r < rank d) :
    countAbove R (balanceDown R rank all r L) d = countAbove R L d := by
  induction r generalizing L with
  | zero => exact countAbove_step_higher R rank hmono all L 0 d hd
  | succ r ih =>
    rw [balanceDown, ih _ (by omega)]
    exact countAbove_step_higher R rank hmono all L (r+1) d hd

include hmono heq href in
/-- Counts of all ranks already processed are equal at equal ranks. -/
theorem balanceDown_balanced (all : List β) (hn : all.Nodup) (r : Nat) (L : List β)
    (d e : β) (hd : d ∈ all) (he : e ∈ all) (hde : rank d = rank e) (hbound : rank d ≤ r) :
    countAbove R (balanceDown R rank all r L) d = countAbove R (balanceDown R rank all r L) e := by
  induction r generalizing L with
  | zero =>
    have hr : rank d = 0 := by omega
    rw [balanceDown, countAbove_step_same R rank heq href all L 0 d hn hd hr,
      countAbove_step_same R rank heq href all L 0 e hn he (hde.symm.trans hr)]
  | succ r ih =>
    rw [balanceDown]
    by_cases h : rank d ≤ r
    · exact ih _ h
    · have hr : rank d = r+1 := by omega
      rw [countAbove_balanceDown_higher R rank hmono all r _ d (by omega),
        countAbove_balanceDown_higher R rank hmono all r _ e (by omega),
        countAbove_step_same R rank heq href all L (r+1) d hn hd hr,
        countAbove_step_same R rank heq href all L (r+1) e hn he (hde.symm.trans hr)]

theorem mem_balanceDown_of_mem (all : List β) (r : Nat) (L : List β) (d : β)
    (hd : d ∈ L) : d ∈ balanceDown R rank all r L := by
  induction r generalizing L with
  | zero => exact List.mem_append_left _ hd
  | succ r ih => exact ih _ (List.mem_append_left _ hd)

theorem mem_balanceDown (all : List β) (r : Nat) (L : List β) (d : β)
    (hd : d ∈ all) (hr : rank d ≤ r) : d ∈ balanceDown R rank all r L := by
  induction r generalizing L with
  | zero => exact mem_step_current R rank all L 0 d hd (by omega)
  | succ r ih =>
    by_cases h : rank d ≤ r
    · exact ih _ h
    · exact mem_balanceDown_of_mem R rank all r _ d
        (mem_step_current R rank all L (r+1) d hd (by omega))

include hmono heq href in
/-- Existence statement for the actual descending-rank construction. -/
theorem exists_balanced_list (all : List β) (hn : all.Nodup) (hAll : ∀ d : β, d ∈ all)
    (n : Nat) (hnBound : ∀ d, rank d ≤ n) :
    ∃ L : List β, (∀ d, d ∈ L) ∧
      ∀ d e, rank d = rank e → countAbove R L d = countAbove R L e := by
  refine ⟨balanceDown R rank all n [], ?_, ?_⟩
  · intro d
    exact mem_balanceDown R rank all n [] d (hAll d) (hnBound d)
  · intro d e hde
    exact balanceDown_balanced R rank hmono heq href all hn n [] d e (hAll d) (hAll e) hde (hnBound d)

end SteinerEPPA.Balance
