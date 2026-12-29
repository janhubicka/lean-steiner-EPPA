import SteinerEPPA.Bounds

namespace SteinerEPPA.Balance

variable {β : Type u}

theorem mem_copies_weight (w : β → Nat) (all : List β) (d : β)
    (hd : d ∈ copies w all) : 0 < w d := by
  induction all with
  | nil => simp [copies] at hd
  | cons x xs ih =>
    rw [copies,List.mem_append] at hd
    rcases hd with hd | hd
    · obtain ⟨hp,rfl⟩ := List.mem_replicate.mp hd
      omega
    · exact ih hd

theorem step_members_rank (R : β → β → Bool) (rank : β → Nat) (all L : List β)
    (r : Nat) (hL : ∀ d ∈ L, r < rank d) :
    ∀ d ∈ step R rank all L r, r ≤ rank d := by
  intro d hd
  rw [step,List.mem_append] at hd
  rcases hd with hd | hd
  · exact Nat.le_of_lt (hL d hd)
  · have H := mem_copies_weight _ _ _ hd
    by_cases hr : rank d = r
    · omega
    · simp [weight,hr] at H

theorem maxCount_le (R : β → β → Bool) (rank : β → Nat) (all L : List β) (r b : Nat)
    (h : ∀ d ∈ all, rank d = r → countAbove R L d ≤ b) :
    maxCount R rank L r all ≤ b := by
  induction all with
  | nil => simp [maxCount]
  | cons d ds ih =>
    rw [maxCount]
    apply Nat.max_le.mpr
    refine ⟨?_,ih (fun d hd => h d (List.mem_cons_of_mem _ hd))⟩
    by_cases he : rank d = r
    · simp [he,h d (List.mem_cons_self ..) he]
    · simp [he]

/-- A general bound certificate for the descending-rank list algorithm.
The local estimate uses only entries of larger rank, and only the
already-established bounds on their upper counts. -/
theorem balanceDown_bound (R : β → β → Bool) (rank cap : β → Nat)
    (all : List β) (hn : all.Nodup) (hAll : ∀ d, d ∈ all)
    (hmono : ∀ a b, R a b = true → rank a ≤ rank b)
    (heq : ∀ a b, R a b = true → rank a = rank b → a = b)
    (href : ∀ a, R a a = true)
    (hcap : ∀ a b, rank a = rank b → cap a = cap b)
    (localBound : ∀ (r : Nat) (L : List β) (d : β), rank d = r →
      (∀ a ∈ L, r < rank a) →
      (∀ a, r < rank a → countAbove R L a ≤ cap a) →
      countAbove R L d + 1 ≤ cap d)
    (r : Nat) (L : List β)
    (hL : ∀ d ∈ L, r < rank d)
    (hhigher : ∀ d, r < rank d → countAbove R L d ≤ cap d) :
    ∀ d, countAbove R (balanceDown R rank all r L) d ≤ cap d := by
  have oneStep (r : Nat) (L : List β)
      (hL : ∀ d ∈ L, r < rank d)
      (hhigher : ∀ d, r < rank d → countAbove R L d ≤ cap d) :
      ∀ d, r ≤ rank d → countAbove R (step R rank all L r) d ≤ cap d := by
    intro d hd
    by_cases h : r < rank d
    · rw [countAbove_step_higher R rank hmono all L r d h]
      exact hhigher d h
    · have hr : rank d = r := by omega
      rw [countAbove_step_same R rank heq href all L r d hn (hAll d) hr]
      have hcapPos : 1 ≤ cap d := by have H := localBound r L d hr hL hhigher; omega
      have hmax := maxCount_le R rank all L r (cap d - 1) (fun d' _ hr' => by
        have hcap' := hcap d' d (hr'.trans hr.symm)
        have H := localBound r L d' hr' hL hhigher
        omega)
      omega
  induction r generalizing L with
  | zero =>
    intro d
    exact oneStep 0 L hL hhigher d (Nat.zero_le _)
  | succ r ih =>
    rw [balanceDown]
    apply ih
    · intro d hd
      have H := step_members_rank R rank all L (r+1) hL d hd
      omega
    · intro d hd
      exact oneStep (r+1) L hL hhigher d (by omega)

end SteinerEPPA.Balance

namespace SteinerEPPA.Counting

variable {α : Type u} {β : Type v}

theorem sum_map_add (K : List α) (f g : α → Nat) :
    (K.map (fun x => f x + g x)).sum = (K.map f).sum + (K.map g).sum := by
  induction K with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    omega

theorem countP_sum_indicator (K : List α) (f : α → Bool) :
    (K.map (fun x => if f x = true then 1 else 0)).sum = K.countP f := by
  induction K with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,List.countP_cons,ih]
    omega

/-- Double-count a finite incidence relation. The occurrences in a list
are counted with multiplicity, so no deduplication assumption is needed. -/
theorem incidence_sum (L : List β) (K : List α) (q : α → β → Bool) :
    (L.map (fun d => K.countP (fun x => q x d))).sum =
      (K.map (fun x => L.countP (q x))).sum := by
  induction L with
  | nil =>
    change 0 = (K.map (fun _ => 0)).sum
    induction K with
    | nil => rfl
    | cons x xs ih =>
      change 0 = 0 + (xs.map (fun _ => 0)).sum
      rw [Nat.zero_add, ← ih]
  | cons d ds ih =>
    rw [List.map_cons,List.sum_cons,ih]
    simp only [List.countP_cons]
    rw [sum_map_add,countP_sum_indicator]
    omega

theorem sum_map_le_mul (K : List α) (f : α → Nat) (b : Nat)
    (h : ∀ x ∈ K, f x ≤ b) : (K.map f).sum ≤ K.length * b := by
  induction K with
  | nil => simp
  | cons x xs ih =>
    have H := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hx := h x (List.mem_cons_self ..)
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem mul_countP_le_sum (L : List β) (p : β → Bool) (f : β → Nat) (b : Nat)
    (h : ∀ d ∈ L, p d = true → b ≤ f d) : b * L.countP p ≤ (L.map f).sum := by
  induction L with
  | nil => simp
  | cons d ds ih =>
    have H := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    cases hp : p d
    · simp only [List.countP_cons,hp,Bool.false_eq_true,ite_false,Nat.add_zero,List.map_cons,List.sum_cons]
      omega
    · have hd := h d (List.mem_cons_self ..) hp
      simp only [List.countP_cons,hp,ite_true,List.map_cons,List.sum_cons,Nat.mul_add,Nat.mul_one]
      omega

theorem incidence_bound (L : List β) (K : List α) (p : β → Bool) (q : α → β → Bool)
    (a b : Nat)
    (hrow : ∀ d ∈ L, p d = true → a ≤ K.countP (fun x => q x d))
    (hcol : ∀ x ∈ K, L.countP (q x) ≤ b) :
    a * L.countP p ≤ K.length * b := by
  have h := mul_countP_le_sum L p _ a hrow
  rw [incidence_sum] at h
  exact Nat.le_trans h (sum_map_le_mul K _ b hcol)

end SteinerEPPA.Counting

namespace SteinerEPPA.System

variable {α : Type u} (M : System α)

noncomputable def addHull (D : M.ClosedCode) (x : α) : M.ClosedCode := by
  classical
  exact ⟨fun y => decide (M.closure (fun z => D.val z = true ∨ z = x) y),
    by simpa using M.closure_closed (fun z => D.val z = true ∨ z = x)⟩

theorem addHull_contains (D : M.ClosedCode) (x : α) : M.closedContains D (M.addHull D x) = true := by
  classical
  apply (M.closedContains_iff _ _).2
  intro y hy
  change decide (M.closure (fun z => D.val z = true ∨ z = x) y) = true
  exact decide_eq_true (M.subset_closure _ (Or.inl hy))

theorem addHull_point (D : M.ClosedCode) (x : α) : (M.addHull D x).val x = true := by
  classical
  change decide (M.closure (fun z => D.val z = true ∨ z = x) x) = true
  exact decide_eq_true (M.subset_closure _ (Or.inr rfl))

theorem addHull_le (D E : M.ClosedCode) (x : α) :
    M.closedContains (M.addHull D x) E = true ↔ M.closedContains D E = true ∧ E.val x = true := by
  classical
  constructor
  · intro h
    have H := (M.closedContains_iff _ _).1 h
    exact ⟨(M.closedContains_iff _ _).2 (fun y hy => H y
      ((M.closedContains_iff _ _).1 (M.addHull_contains D x) y hy)), H x (M.addHull_point D x)⟩
  · rintro ⟨h,hx⟩
    apply (M.closedContains_iff _ _).2
    intro y hy
    change decide (M.closure (fun z => D.val z = true ∨ z = x) y) = true at hy
    exact (of_decide_eq_true hy) _ E.property (fun z hz => hz.elim
      (fun hzD => (M.closedContains_iff _ _).1 h z hzD) (fun he => he.symm ▸ hx))

theorem addHull_rank_lt (ground : List α) (hAll : ∀ x, x ∈ ground) (D : M.ClosedCode)
    (x : α) (hx : D.val x = false) :
    M.closedRank ground D < M.closedRank ground (M.addHull D x) := by
  have h := M.addHull_contains D x
  have hne : D ≠ M.addHull D x := by
    intro he
    have H := M.addHull_point D x
    rw [← he,hx] at H
    contradiction
  have hle := M.closedRank_mono ground _ _ h
  have hnr : M.closedRank ground D ≠ M.closedRank ground (M.addHull D x) :=
    fun he => hne (M.closedRank_eq ground hAll _ _ h he)
  omega

def outside (ground : List α) (D : M.ClosedCode) : List α :=
  ground.filter (fun x => !D.val x)

theorem rank_partition (ground : List α) (D E : M.ClosedCode)
    (hDE : M.closedContains D E = true) :
    M.closedRank ground E = M.closedRank ground D + (M.outside ground D).countP E.val := by
  have H := List.countP_eq_countP_filter_add ground E.val D.val
  have H' : (ground.filter D.val).countP E.val = (ground.filter D.val).length :=
    List.countP_eq_length.mpr (fun x hx => (M.closedContains_iff _ _).1 hDE x (List.mem_filter.mp hx).2)
  rw [H',← List.countP_eq_length_filter] at H
  exact H

theorem outside_length (ground : List α) (D : M.ClosedCode) :
    (M.outside ground D).length = ground.length - M.closedRank ground D := by
  have H := List.countP_eq_countP_filter_add ground (fun _ => true) D.val
  simp only [List.countP_true] at H
  rw [← List.countP_eq_length_filter] at H
  change ground.length = M.closedRank ground D + (M.outside ground D).length at H
  omega

/-- Count the incidences between entries above D and points outside D.
If each such entry has at least a new points, and each point belongs
to at most b of those entries, then a times the number of entries
is at most (n-|D|) times b. -/
theorem upper_incidence_bound (ground : List α) (D : M.ClosedCode) (L : List M.ClosedCode)
    (a b : Nat)
    (hrow : ∀ E ∈ L, M.closedContains D E = true →
      a ≤ M.closedRank ground E - M.closedRank ground D)
    (hcol : ∀ x ∈ M.outside ground D, Balance.countAbove M.closedContains L (M.addHull D x) ≤ b) :
    a * Balance.countAbove M.closedContains L D ≤ (ground.length - M.closedRank ground D) * b := by
  have H := Counting.incidence_bound L (M.outside ground D) (M.closedContains D)
    (fun x E => M.closedContains (M.addHull D x) E) a b (by
      intro E hE hDE
      have hh := M.rank_partition ground D E hDE
      have heq : (M.outside ground D).countP (fun x => M.closedContains (M.addHull D x) E) =
          (M.outside ground D).countP E.val := by
        apply List.countP_congr
        intro x hx
        rw [M.addHull_le]
        simp [hDE]
      rw [heq]
      have h := hrow E hE hDE
      omega) hcol
  simpa only [Balance.countAbove,M.outside_length] using H

/-- The integer sequence a_0=1, a_(t+1)=1+(t+1)a_t of the paper. -/
def factorialBound : Nat → Nat
  | 0 => 1
  | t+1 => 1 + (t+1) * factorialBound t

theorem factorialBound_step (t : Nat) : factorialBound t ≤ factorialBound (t+1) := by
  rw [factorialBound]
  have h := Nat.mul_le_mul_right (factorialBound t) (show 1 ≤ t+1 by omega)
  simp only [Nat.one_mul] at h
  omega

theorem factorialBound_mono {t u : Nat} (h : t ≤ u) : factorialBound t ≤ factorialBound u := by
  induction u with
  | zero =>
    have ht : t = 0 := by omega
    exact ht ▸ Nat.le_refl _
  | succ u ih =>
    by_cases htu : t ≤ u
    · exact Nat.le_trans (ih htu) (factorialBound_step u)
    · have ht : t = u+1 := by omega
      exact ht ▸ Nat.le_refl _

/-- A rank-r step adds enough copies to attain no more than a_(n-r). -/
theorem factorial_local_bound (ground : List α) (hAll : ∀ x, x ∈ ground)
    (r : Nat) (L : List M.ClosedCode) (D : M.ClosedCode)
    (hr : M.closedRank ground D = r)
    (hL : ∀ E ∈ L, r < M.closedRank ground E)
    (hhigh : ∀ E, r < M.closedRank ground E →
      Balance.countAbove M.closedContains L E ≤ factorialBound (ground.length - M.closedRank ground E)) :
    Balance.countAbove M.closedContains L D + 1 ≤ factorialBound (ground.length - M.closedRank ground D) := by
  let t := ground.length - M.closedRank ground D
  have H := M.upper_incidence_bound ground D L 1 (factorialBound (t-1))
    (fun E hE _ => by have h := hL E hE; omega) (by
      intro x hx
      have hxD : D.val x = false := by
        have h := (List.mem_filter.mp hx).2
        cases hh : D.val x <;> simp_all
      have h := M.addHull_rank_lt ground hAll D x hxD
      have h' := hhigh (M.addHull D x) (by omega)
      exact Nat.le_trans h' (factorialBound_mono (by omega)))
  change 1 * Balance.countAbove M.closedContains L D ≤ t * factorialBound (t-1) at H
  rw [Nat.one_mul] at H
  change Balance.countAbove M.closedContains L D + 1 ≤ factorialBound t
  cases ht : t with
  | zero =>
    rw [ht,Nat.zero_mul] at H
    rw [factorialBound]
    omega
  | succ u =>
    rw [ht,Nat.add_sub_cancel] at H
    rw [factorialBound]
    omega

/-- The concrete balanced list chosen by the existence proof. -/
noncomputable def balancedList (ground : List α) : List M.ClosedCode :=
  Balance.balanceDown M.closedContains (M.closedRank ground) (M.closedCodeEnum ground) ground.length []

theorem balancedList_factorial_upper (ground : List α) (hAll : ∀ x, x ∈ ground)
    (D : M.ClosedCode) :
    Balance.countAbove M.closedContains (M.balancedList ground) D ≤
      factorialBound (ground.length - M.closedRank ground D) :=
  Balance.balanceDown_bound M.closedContains (M.closedRank ground)
    (fun D => factorialBound (ground.length - M.closedRank ground D))
    (M.closedCodeEnum ground) (M.closedCodeEnum_nodup ground) (M.closedCodeEnum_complete ground hAll)
    (M.closedRank_mono ground) (M.closedRank_eq ground hAll) M.closedContains_refl
    (fun a b h => by rw [h])
    (M.factorial_local_bound ground hAll) ground.length [] (by simp) (by simp [Balance.countAbove]) D

def emptyCode : M.ClosedCode := ⟨fun _ => false, by intro a b c _ h; contradiction⟩

theorem empty_rank (ground : List α) : M.closedRank ground M.emptyCode = 0 := by
  simp [closedRank,emptyCode]

theorem empty_contains (D : M.ClosedCode) : M.closedContains M.emptyCode D = true :=
  (M.closedContains_iff _ _).2 (fun _ h => by contradiction)

theorem empty_upper (L : List M.ClosedCode) : Balance.countAbove M.closedContains L M.emptyCode = L.length :=
  List.countP_eq_length.mpr (fun D _ => M.empty_contains D)

/-- The general closed-set-list size bound, in the recurrence form of a_n. -/
theorem balancedList_factorial_bound (ground : List α) (hAll : ∀ x, x ∈ ground) :
    (M.balancedList ground).length ≤ factorialBound ground.length := by
  have h := M.balancedList_factorial_upper ground hAll M.emptyCode
  rwa [M.empty_upper,M.empty_rank,Nat.sub_zero] at h


/-- Iterate the rational factors (n+1)/2^j with downward rounding.
The resulting integer bound is no larger than their exact product. -/
def dyadic (n j : Nat) : Nat → Nat
  | 0 => 1
  | t+1 => ( (n+1) * dyadic n (j+1) t ) / (2^j)

def dyadicCap (n h j : Nat) : Nat := dyadic n j (h-j)

theorem dyadicCap_top (n h : Nat) : dyadicCap n h h = 1 := by
  simp [dyadicCap,dyadic]

theorem dyadicCap_step (n h j : Nat) (hj : j < h) :
    dyadicCap n h j = ((n+1)*dyadicCap n h (j+1))/(2^j) := by
  have he : h-j = (h-(j+1))+1 := by omega
  unfold dyadicCap
  rw [he,dyadic]

theorem two_pow_pos (j : Nat) : 0 < 2^j := Nat.pow_pos_iff.mpr (Or.inl (by decide))

theorem dyadicCap_step_le (n h j : Nat) (hj : j < h) (hh : 2^h ≤ n+1) :
    dyadicCap n h (j+1) ≤ dyadicCap n h j := by
  rw [dyadicCap_step n h j hj]
  apply (Nat.le_div_iff_mul_le (two_pow_pos j)).2
  have hpow := Nat.pow_le_pow_right (show 0 < 2 by decide) (Nat.le_of_lt hj)
  have he := Nat.le_trans hpow hh
  simpa only [Nat.mul_comm] using Nat.mul_le_mul_right (dyadicCap n h (j+1)) he

theorem dyadicCap_anti (n h j k : Nat) (hjk : j ≤ k) (hk : k ≤ h) (hh : 2^h ≤ n+1) :
    dyadicCap n h k ≤ dyadicCap n h j := by
  induction k with
  | zero =>
    have he : j = 0 := by omega
    exact he ▸ Nat.le_refl _
  | succ k ih =>
    by_cases hj : j ≤ k
    · exact Nat.le_trans (dyadicCap_step_le n h k (by omega) hh) (ih hj (by omega))
    · have he : j = k+1 := by omega
      exact he ▸ Nat.le_refl _

theorem dyadicCap_pos (n h j : Nat) (hj : j ≤ h) (hh : 2^h ≤ n+1) :
    1 ≤ dyadicCap n h j := by
  have H := dyadicCap_anti n h j h hj (Nat.le_refl h) hh
  rwa [dyadicCap_top] at H

theorem log2_rank_mono {a b : Nat} (h : a ≤ b) :
    (a+1).log2 ≤ (b+1).log2 := by
  apply (Nat.le_log2 (by omega)).2
  exact Nat.le_trans (Nat.log2_self_le (by omega)) (by omega)

theorem dyadic_local_bound (ground : List α) (hn : ground.Nodup) (hAll : ∀ x, x ∈ ground)
    (hM : M.Complete) (r : Nat) (L : List M.ClosedCode) (D : M.ClosedCode)
    (hr : M.closedRank ground D = r)
    (hL : ∀ E ∈ L, r < M.closedRank ground E)
    (hhigh : ∀ E, r < M.closedRank ground E →
      Balance.countAbove M.closedContains L E ≤
        dyadicCap ground.length (ground.length+1).log2 (M.closedRank ground E+1).log2) :
    Balance.countAbove M.closedContains L D + 1 ≤
      dyadicCap ground.length (ground.length+1).log2 (M.closedRank ground D+1).log2 := by
  let n := ground.length
  let s := M.closedRank ground D
  let h := (n+1).log2
  let j := (s+1).log2
  have hs : s ≤ n := List.countP_le_length
  have hjh : j ≤ h := log2_rank_mono hs
  have hpow : 2^h ≤ n+1 := Nat.log2_self_le (by omega)
  have hlow : 2^j ≤ s+1 := Nat.log2_self_le (by omega)
  change Balance.countAbove M.closedContains L D + 1 ≤ dyadicCap n h j
  by_cases hj : j = h
  · have hzero : Balance.countAbove M.closedContains L D = 0 := by
      apply List.countP_eq_zero.mpr
      intro E hE hDE
      have hsr := hL E hE
      have hne : D ≠ E := fun he => by rw [he] at hr; omega
      have hg := M.closed_growth ground hn hAll hM D E hDE hne
      have hEr : M.closedRank ground E ≤ n := List.countP_le_length
      have hnot : ¬ 2^(h+1) ≤ n+1 := by
        intro H
        have heh := (Nat.le_log2 (n := n+1) (by omega)).2 H
        change h+1 ≤ h at heh
        omega
      apply hnot
      rw [Nat.pow_succ,← hj]
      omega
    rw [hj,dyadicCap_top,hzero]
    exact Nat.le_refl _
  · have hjlt : j < h := by omega
    let B := dyadicCap n h (j+1)
    have hB : 1 ≤ B := dyadicCap_pos n h (j+1) (by omega) hpow
    have H := M.upper_incidence_bound ground D L (s+1) B (by
      intro E hE hDE
      have hsr := hL E hE
      have hne : D ≠ E := fun he => by rw [he] at hr; omega
      have hg := M.closed_growth ground hn hAll hM D E hDE hne
      omega) (by
      intro x hx
      have hxD : D.val x = false := by
        have h := (List.mem_filter.mp hx).2
        cases hh : D.val x <;> simp_all
      have hlt := M.addHull_rank_lt ground hAll D x hxD
      have hne : D ≠ M.addHull D x := by intro he; rw [← he] at hlt; omega
      have hg := M.closed_growth ground hn hAll hM D (M.addHull D x) (M.addHull_contains D x) hne
      have hlevel : j+1 ≤ (M.closedRank ground (M.addHull D x)+1).log2 := by
        apply (Nat.le_log2 (by omega)).2
        rw [Nat.pow_succ]
        omega
      have hle : (M.closedRank ground (M.addHull D x)+1).log2 ≤ h :=
        log2_rank_mono List.countP_le_length
      exact Nat.le_trans (hhigh (M.addHull D x) (by omega))
        (dyadicCap_anti n h (j+1) _ hlevel hle hpow))
    change (s+1) * Balance.countAbove M.closedContains L D ≤ (n-s)*B at H
    rw [dyadicCap_step n h j hjlt]
    change Balance.countAbove M.closedContains L D + 1 ≤ ((n+1)*B)/(2^j)
    apply (Nat.le_div_iff_mul_le (two_pow_pos j)).2
    have H' := Nat.mul_le_mul_left (s+1) hB
    simp only [Nat.mul_one] at H'
    calc
      _ ≤ (Balance.countAbove M.closedContains L D + 1)*(s+1) :=
        Nat.mul_le_mul_left _ hlow
      _ = (s+1)*Balance.countAbove M.closedContains L D + (s+1) := by
        rw [Nat.mul_comm (Balance.countAbove M.closedContains L D + 1), Nat.mul_add,Nat.mul_one]
      _ ≤ (n-s)*B + (s+1)*B := by
        apply Nat.add_le_add H
        simpa only [Nat.mul_comm] using H'
      _ = (n+1)*B := by
        rw [← Nat.add_mul]
        have he : n-s+(s+1) = n+1 := by omega
        rw [he]

theorem balancedList_dyadic_upper (ground : List α) (hn : ground.Nodup) (hAll : ∀ x, x ∈ ground)
    (hM : M.Complete) (D : M.ClosedCode) :
    Balance.countAbove M.closedContains (M.balancedList ground) D ≤
      dyadicCap ground.length (ground.length+1).log2 (M.closedRank ground D+1).log2 :=
  Balance.balanceDown_bound M.closedContains (M.closedRank ground)
    (fun D => dyadicCap ground.length (ground.length+1).log2 (M.closedRank ground D+1).log2)
    (M.closedCodeEnum ground) (M.closedCodeEnum_nodup ground) (M.closedCodeEnum_complete ground hAll)
    (M.closedRank_mono ground) (M.closedRank_eq ground hAll) M.closedContains_refl
    (fun a b h => by rw [h])
    (M.dyadic_local_bound ground hn hAll hM) ground.length [] (by simp) (by simp [Balance.countAbove]) D

/-- The product's exponent: j+(j+1)+...+(j+t-1). -/
def intervalSum (j : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => j + intervalSum (j+1) t

theorem dyadic_product_bound (n j t : Nat) :
    (2^intervalSum j t) * dyadic n j t ≤ (n+1)^t := by
  induction t generalizing j with
  | zero => simp [intervalSum,dyadic]
  | succ t ih =>
    rw [intervalSum,dyadic,Nat.pow_add,Nat.pow_succ]
    have H := Nat.mul_div_le ((n+1)*dyadic n (j+1) t) (2^j)
    calc
      _ = 2^intervalSum (j+1) t * (2^j * (((n+1)*dyadic n (j+1) t)/(2^j))) := by
        simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
      _ ≤ 2^intervalSum (j+1) t * ((n+1)*dyadic n (j+1) t) := Nat.mul_le_mul_left _ H
      _ = (2^intervalSum (j+1) t * dyadic n (j+1) t) * (n+1) := by
        simp only [Nat.mul_assoc,Nat.mul_comm]
      _ ≤ (n+1)^t * (n+1) := Nat.mul_le_mul_right _ (ih (j+1))

/-- The sharper complete-system bound, with denominator cleared and
the exponent written as the sum of 0 through h-1. -/
theorem balancedList_dyadic_bound (ground : List α) (hn : ground.Nodup) (hAll : ∀ x, x ∈ ground)
    (hM : M.Complete) :
    2^intervalSum 0 (ground.length+1).log2 * (M.balancedList ground).length ≤
      (ground.length+1)^(ground.length+1).log2 := by
  have H := M.balancedList_dyadic_upper ground hn hAll hM M.emptyCode
  rw [M.empty_upper,M.empty_rank,Nat.zero_add,show Nat.log2 1 = 0 by decide] at H
  have Q := dyadic_product_bound ground.length 0 (ground.length+1).log2
  exact Nat.le_trans (Nat.mul_le_mul_left _ H) Q


theorem intervalSum_shift (j t : Nat) : intervalSum (j+1) t = intervalSum j t + t := by
  induction t generalizing j with
  | zero => rfl
  | succ t ih =>
    rw [intervalSum,intervalSum,ih (j+1)]
    omega

theorem intervalSum_zero_succ (t : Nat) : intervalSum 0 (t+1) = intervalSum 0 t + t := by
  rw [intervalSum,intervalSum_shift 0 t,Nat.zero_add]

/-- The arithmetic identity for the binomial(h,2) exponent. -/
theorem intervalSum_chooseTwo (h : Nat) : 2 * intervalSum 0 h = h*(h-1) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [intervalSum_zero_succ,Nat.mul_add,ih,Nat.add_sub_cancel]
    cases h with
    | zero => rfl
    | succ k =>
      have he : (k+1-1)+1 = k+1 := by omega
      have hh : (k+1)*(k+1-1)+(k+1) = (k+1)*(k+1) := by
        simpa only [Nat.mul_one,he] using (Nat.mul_add (k+1) (k+1-1) 1).symm
      calc
        _ = ((k+1)*(k+1-1)+(k+1))+(k+1) := by
          omega
        _ = (k+1)*(k+1)+(k+1) := by rw [hh]
        _ = (k+1+1)*(k+1) := by
          simpa only [Nat.one_mul] using (Nat.add_mul (k+1) 1 (k+1)).symm

theorem intervalSum_eq_chooseTwo (h : Nat) : intervalSum 0 h = h*(h-1)/2 := by
  rw [← intervalSum_chooseTwo h, Nat.mul_comm, Nat.mul_div_cancel _ (by decide : 0 < 2)]

/-- The denominator-cleared form of the paper's sharper bound with
h=floor(log_2(n+1)) and exponent binom(h,2). -/
theorem balancedList_complete_bound (ground : List α) (hn : ground.Nodup) (hAll : ∀ x, x ∈ ground)
    (hM : M.Complete) :
    let h := (ground.length+1).log2
    2^(h*(h-1)/2) * (M.balancedList ground).length ≤ (ground.length+1)^h := by
  dsimp
  rw [← intervalSum_eq_chooseTwo]
  exact M.balancedList_dyadic_bound ground hn hAll hM


end SteinerEPPA.System
