import SteinerEPPA.CodeAction

namespace SteinerEPPA.SizeArithmetic

/-- Natural-number factorial, provided locally to avoid a Mathlib dependency. -/
def factorial : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*factorial n

theorem factorial_pos (n : Nat) : 0 < factorial n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos (by omega) ih

theorem factorial_dvd {j n : Nat} (h : j ≤ n) : factorial j ∣ factorial n := by
  induction n with
  | zero =>
    have he : j = 0 := by omega
    subst j
    exact Nat.dvd_refl _
  | succ n ih =>
    by_cases hj : j ≤ n
    · obtain ⟨k,hk⟩ := ih hj
      refine ⟨(n+1)*k,?_⟩
      rw [factorial,hk]
      ac_rfl
    · have he : j = n+1 := by omega
      subst j
      exact Nat.dvd_refl _

/-- The factorial recurrence grows by at most three times n!. -/
theorem factorialBound_le (n : Nat) (hn : 1 ≤ n) :
    System.factorialBound n + 1 ≤ 3 * factorial n := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => decide
    | succ t =>
      have H := Nat.mul_le_mul_left (t+2) (ih (by omega))
      rw [System.factorialBound,factorial]
      change 1 + (t+2) * System.factorialBound (t+1) + 1 ≤ 3*((t+2)*factorial (t+1))
      simp only [Nat.mul_add,Nat.mul_one] at H
      calc
        _ ≤ (t+2) * System.factorialBound (t+1) + (t+2) := by omega
        _ ≤ (t+2)*(3*factorial (t+1)) := H
        _ = _ := by ac_rfl

/-- Sum of the integer terms n!/j!, in increasing denominator order. -/
def factorialSum (n : Nat) : Nat :=
  ((List.range (n+1)).map (fun j => factorial n / factorial j)).sum

theorem factorialSum_step (n : Nat) :
    factorialSum (n+1) = 1 + (n+1) * factorialSum n := by
  unfold factorialSum
  rw [List.range_succ,List.map_append,List.sum_append]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,
    Nat.div_self (factorial_pos _)]
  have he : (List.range (n+1)).map (fun j => factorial (n+1) / factorial j) =
      (List.range (n+1)).map (fun j => (n+1)*(factorial n / factorial j)) := by
    apply List.map_congr_left
    intro j hj
    rw [factorial,Nat.mul_div_assoc _ (factorial_dvd (by
      have := List.mem_range.mp hj
      omega))]
  rw [he]
  have H (L : List Nat) : (L.map (fun j => (n+1)*(factorial n / factorial j))).sum =
      (n+1)*(L.map (fun j => factorial n / factorial j)).sum := by
    induction L with
    | nil => simp
    | cons j L ih => simp [ih,Nat.mul_add]
  rw [H,Nat.add_comm]

/-- The closed form in the paper, with each rational term already multiplied
by n!, so all operations are exact natural-number operations. -/
theorem factorialBound_sum (n : Nat) : System.factorialBound n = factorialSum n := by
  induction n with
  | zero => decide
  | succ n ih => rw [System.factorialBound,factorialSum_step,ih]

/-- Pascal's recurrence for the binomial coefficient. -/
def choose : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 1
  | n+1, k+1 => choose n k + choose n (k+1)

theorem choose_zero (n : Nat) : choose n 0 = 1 := by cases n <;> rfl

theorem choose_outside (n k : Nat) (h : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero => cases k <;> simp_all [choose]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [choose,ih k (by omega),ih (k+1) (by omega)]

theorem choose_diagonal (n : Nat) : choose n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [choose,ih,choose_outside n (n+1) (by omega)]

theorem choose_one (n : Nat) : choose n 1 = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [choose,choose_zero,ih,Nat.add_comm]

theorem choose_nextToDiagonal (n : Nat) : choose (n+1) n = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [choose,ih,choose_diagonal]

theorem choose_le_pow (n k : Nat) : choose n k ≤ 2^n := by
  induction n generalizing k with
  | zero => cases k <;> simp [choose]
  | succ n ih =>
    cases k with
    | zero => simp [choose,Nat.one_le_pow]
    | succ k =>
      rw [choose,Nat.pow_succ]
      have h := ih k
      have h' := ih (k+1)
      omega

/-- Every nontrivial binomial coefficient is at least the ground size. -/
theorem choose_interior (n k : Nat) (hk : 0 < k) (hkn : k < n) :
    n ≤ choose n k := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    by_cases h₁ : k = 1
    · subst k
      rw [choose_one]
      exact Nat.le_refl _
    · by_cases h₂ : k = n
      · subst k
        rw [choose_nextToDiagonal]
        exact Nat.le_refl _
      · cases k with
        | zero => omega
        | succ k =>
          rw [choose]
          have H := ih k (by omega) (by omega)
          have H' := ih (k+1) (by omega) (by omega)
          omega

theorem nat_le_two_pow (m : Nat) : m ≤ 2^m := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [Nat.pow_succ]
    have H : 0 < 2^m := Nat.pow_pos_iff.mpr (Or.inl (by decide))
    omega

/-- A readable double-exponential upper bound, given the witness formula. -/
theorem ordinary_formula_bound (m k : Nat) (hm : 1 ≤ m) (hk : k ≤ m) :
    choose m k * 2^(k * choose (m-1) (k-1)-1) ≤ 2^(2^(2*m)) := by
  have HC := choose_le_pow m k
  have HR := choose_le_pow (m-1) (k-1)
  have H₁ : k * choose (m-1) (k-1) ≤ 2^(2*m-1) := by
    calc
      _ ≤ 2^m * 2^(m-1) := Nat.mul_le_mul (Nat.le_trans hk (nat_le_two_pow m)) HR
      _ = _ := by rw [← Nat.pow_add]; congr 1; omega
  have H₂ : m ≤ 2^(2*m-1) :=
    Nat.le_trans (nat_le_two_pow m) (Nat.pow_le_pow_right (by decide) (by omega))
  calc
    _ ≤ 2^m * 2^(k * choose (m-1) (k-1)-1) := Nat.mul_le_mul_right _ HC
    _ = 2^(m + (k * choose (m-1) (k-1)-1)) := (Nat.pow_add ..).symm
    _ ≤ 2^(2^(2*m)) := by
      apply Nat.pow_le_pow_right (by decide)
      have H₃ : 2^(2*m) = 2^(2*m-1)*2 := by
        conv => lhs; rw [show 2*m = (2*m-1)+1 by omega,Nat.pow_succ]
      omega

/-- The N^4 estimate from the counting paragraph, in integer form. This
uses exactly the formula N = choose(m,k) 2^(k r - 1); connecting that
formula to the cardinality of the valuation family is separate. -/
theorem smaller_formula_bound (m k : Nat)
    (hm : 5 ≤ m) (hk : k < m) (hmajority : m < 2*k) :
    let r := choose (m-1) (k-1)
    let d := 1+m*(1+r)
    let N := choose m k * 2^(k*r-1)
    (2^d-1)^2 < N^4 := by
  dsimp
  let r := choose (m-1) (k-1)
  let c := choose m k
  change (2^(1+m*(1+r))-1)^2 < (c*2^(k*r-1))^4
  have hki : 0 < k := by omega
  have hr : m-1 ≤ r := choose_interior _ _ (by omega) (by omega)
  have hc : m ≤ c := choose_interior _ _ hki hk
  have hkr : 1 ≤ k*r := Nat.mul_pos hki (by omega)
  have H := Nat.mul_le_mul_right r (show m+1 ≤ 2*k by omega)
  have hde : 1+m*(1+r) ≤ (k*r-1)+(k*r-1)+4 := by
    simp only [Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one] at H ⊢
    rw [Nat.mul_assoc] at H
    omega
  let d := 1+m*(1+r)
  let N := c*2^(k*r-1)
  have hab : 2^d < N^2 := by
    calc
      2^d ≤ 2^((k*r-1)+(k*r-1)+4) := Nat.pow_le_pow_right (by decide) hde
      _ = 16 * (2^(k*r-1)*2^(k*r-1)) := by rw [Nat.pow_add,Nat.pow_add]; simp; ac_rfl
      _ < c*c * (2^(k*r-1)*2^(k*r-1)) := by
        apply Nat.mul_lt_mul_of_pos_right
        · have HH := Nat.mul_le_mul (show 5 ≤ c by omega) (show 5 ≤ c by omega)
          omega
        · exact Nat.mul_pos (Nat.pow_pos_iff.mpr (Or.inl (by decide))) (Nat.pow_pos_iff.mpr (Or.inl (by decide)))
      _ = N^2 := by simp only [N,Nat.pow_succ,Nat.pow_zero,Nat.one_mul]; ac_rfl
  have hpow : (2^d-1)^2 < (N^2)^2 :=
    Nat.pow_lt_pow_left (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hab) (by decide)
  rwa [← Nat.pow_mul] at hpow

/-- Actual balanced-list bound in the closed form, rather than only
the recurrence. -/
theorem balancedList_factorial_sum_bound {α : Type u} (M : System α)
    (ground : List α) (hAll : ∀ a, a ∈ ground) :
    (M.balancedList ground).length ≤ factorialSum ground.length := by
  rw [← factorialBound_sum]
  exact M.balancedList_factorial_bound ground hAll

theorem balancedList_factorial_readable {α : Type u} (M : System α)
    (ground : List α) (hAll : ∀ a, a ∈ ground) (hn : 1 ≤ ground.length) :
    (M.balancedList ground).length < 3*factorial ground.length := by
  have H := M.balancedList_factorial_bound ground hAll
  have H' := factorialBound_le ground.length hn
  omega

theorem dyadic_exponent (h : Nat) :
    (h+1)*h = h*(h-1)/2 + h*(h+3)/2 := by
  have H₀ := System.intervalSum_chooseTwo h
  rw [System.intervalSum_eq_chooseTwo] at H₀
  have H₁ : h*(h+3) = h*(h-1) + 4*h := by
    cases h with
    | zero => decide
    | succ t =>
      simp only [Nat.add_sub_cancel,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul]
      omega
  have H₂ : (h+1)*h = h*(h-1)+2*h := by
    cases h with
    | zero => decide
    | succ t =>
      simp only [Nat.add_sub_cancel,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul]
      omega
  rw [H₁,H₂]
  omega

theorem complete_dyadic_readable (n m : Nat)
    (hbound : 2^((n+1).log2*((n+1).log2-1)/2)*m ≤ (n+1)^(n+1).log2) :
    m ≤ 2^((n+1).log2*((n+1).log2+3)/2) := by
  let h := (n+1).log2
  change 2^(h*(h-1)/2)*m ≤ (n+1)^h at hbound
  change m ≤ 2^(h*(h+3)/2)
  have hlog : n+1 < 2^(h+1) := (Nat.log2_lt (by omega)).1 (by omega)
  have H := Nat.le_trans hbound (Nat.pow_le_pow_left (Nat.le_of_lt hlog) h)
  rw [← Nat.pow_mul,dyadic_exponent,Nat.pow_add] at H
  exact Nat.le_of_mul_le_mul_left H (Nat.pow_pos_iff.mpr (Or.inl (by decide)))

theorem balancedList_complete_readable {α : Type u} (M : System α)
    (ground : List α) (hn : ground.Nodup) (hAll : ∀ a, a ∈ ground) (hM : M.Complete) :
    let h := (ground.length+1).log2
    (M.balancedList ground).length ≤ 2^(h*(h+3)/2) :=
  complete_dyadic_readable ground.length _ (M.balancedList_complete_bound ground hn hAll hM)

/-- The arithmetic consequence of the ordinary size formula for arbitrary
partial systems, once the factorial bound on m is available. -/
theorem ordinary_formula_bound_factorial (n m k : Nat) (hm : 1 ≤ m) (hk : k ≤ m)
    (hbound : m ≤ 3 * factorial n) :
    choose m k * 2^(k * choose (m-1) (k-1)-1) ≤ 2^(2^(6*factorial n)) := by
  apply Nat.le_trans (ordinary_formula_bound m k hm hk)
  exact Nat.pow_le_pow_right (by decide)
    (Nat.pow_le_pow_right (by decide) (by omega))

/-- The analogous integer bound for complete source systems. -/
theorem ordinary_formula_bound_complete (n m k : Nat) (hm : 1 ≤ m) (hk : k ≤ m)
    (hbound : 2^((n+1).log2*((n+1).log2-1)/2)*m ≤ (n+1)^(n+1).log2) :
    let h := (n+1).log2
    choose m k * 2^(k * choose (m-1) (k-1)-1) ≤ 2^(2^(2^(h*(h+3)/2+1))) := by
  dsimp
  have H := complete_dyadic_readable n m hbound
  apply Nat.le_trans (ordinary_formula_bound m k hm hk)
  apply Nat.pow_le_pow_right (by decide)
  apply Nat.pow_le_pow_right (by decide)
  rw [Nat.pow_succ,Nat.mul_comm 2]
  omega

end SteinerEPPA.SizeArithmetic
