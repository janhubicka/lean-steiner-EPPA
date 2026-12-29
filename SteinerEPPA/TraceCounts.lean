import SteinerEPPA.FiniteSets

namespace SteinerEPPA.Balance

variable {β : Type u}

/-- The strict supersets of d among the entries. -/
def proper [DecidableEq β] (R : β → β → Bool) (d x : β) : Bool :=
  R d x && decide (x ≠ d)

theorem countAbove_decompose [DecidableEq β] (R : β → β → Bool)
    (href : ∀ a, R a a = true) (L : List β) (d : β) :
    countAbove R L d = L.count d + (L.filter (proper R d)).length := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    unfold countAbove at ih ⊢
    rw [List.countP_cons, List.count_cons, List.filter_cons, ih]
    by_cases h : x = d
    · subst x
      simp [proper, href]; omega
    · cases hR : R d x <;> simp [proper, h, hR, Nat.add_assoc]

/-- Descending-rank inversion: if all containment counts agree, then all
exact multiplicities agree. This is the subtraction-of-strict-supersets step
used in Section 3 on the trace lattices. It does not require the lists to be
without repetitions. -/
theorem exact_counts_of_upper_counts [DecidableEq β] (R : β → β → Bool) (rank : β → Nat)
    (href : ∀ a, R a a = true)
    (hstrict : ∀ d e, R d e = true → e ≠ d → rank d < rank e)
    (n : Nat) (hbound : ∀ d, rank d ≤ n) (L K : List β)
    (hcounts : ∀ d, countAbove R L d = countAbove R K d) : ∀ d, L.count d = K.count d := by
  have H : ∀ t, ∀ d : β, n - rank d = t → L.count d = K.count d := by
    intro t
    induction t using Nat.strongRecOn with
    | ind t ih =>
      intro d ht
      have hp : (L.filter (proper R d)).Perm (K.filter (proper R d)) := by
        apply List.perm_iff_count.mpr
        intro e
        cases h : proper R d e with
        | false =>
          have hL : e ∉ L.filter (proper R d) := fun he => by
            have := (List.mem_filter.mp he).2
            rw [h] at this
            contradiction
          have hK : e ∉ K.filter (proper R d) := fun he => by
            have := (List.mem_filter.mp he).2
            rw [h] at this
            contradiction
          rw [List.count_eq_zero_of_not_mem hL, List.count_eq_zero_of_not_mem hK]
        | true =>
          have he : R d e = true ∧ e ≠ d := by simpa [proper] using h
          have hr := hstrict d e he.1 he.2
          have heBound := hbound e
          have hdBound := hbound d
          have ht' : n - rank e < t := by omega
          rw [List.count_filter h, List.count_filter h]
          exact ih _ ht' e rfl
      have h := hcounts d
      rw [countAbove_decompose R href L d, countAbove_decompose R href K d, hp.length_eq] at h
      omega
  intro d
  exact H _ d rfl

end SteinerEPPA.Balance

namespace SteinerEPPA.System

variable {α : Type u} (M : System α)

/-- The trace C ∩ D of a closed set on a closed domain is closed. -/
def closedTrace (C D : M.ClosedCode) : M.ClosedCode :=
  ⟨fun x => C.val x && D.val x, by
    intro a b c he ha hb
    obtain ⟨haC, haD⟩ := Bool.and_eq_true .. ▸ ha
    obtain ⟨hbC, hbD⟩ := Bool.and_eq_true .. ▸ hb
    exact (Bool.and_eq_true ..).mpr ⟨C.property he haC hbC, D.property he haD hbD⟩⟩

/-- For F ⊆ D, the number of traces on D containing F is the original
number of closed-list entries containing F. -/
theorem trace_upper_counts (L : List M.ClosedCode) (F D : M.ClosedCode)
    (hFD : M.closedContains F D = true) :
    Balance.countAbove M.closedContains (L.map (fun C => M.closedTrace C D)) F =
      Balance.countAbove M.closedContains L F := by
  unfold Balance.countAbove
  rw [List.countP_map]
  apply List.countP_congr
  intro C _
  change M.closedContains F (M.closedTrace C D) = true ↔ M.closedContains F C = true
  rw [M.closedContains_iff, M.closedContains_iff]
  constructor
  · intro h x hx
    exact ((Bool.and_eq_true ..).mp (h x hx)).1
  · intro h x hx
    exact (Bool.and_eq_true ..).mpr ⟨h x hx, (M.closedContains_iff F D).1 hFD x hx⟩

theorem closedRank_strict (ground : List α) (hAll : ∀ i, i ∈ ground) (d e : M.ClosedCode)
    (he : M.closedContains d e = true) (hne : e ≠ d) : M.closedRank ground d < M.closedRank ground e := by
  have hm := M.closedRank_mono ground d e he
  have hn : M.closedRank ground d ≠ M.closedRank ground e := fun h => hne (M.closedRank_eq ground hAll d e he h).symm
  omega

/-- Exact multiplicity of a closed trace. -/
noncomputable def exactTraceCount (L : List M.ClosedCode) (d : M.ClosedCode) : Nat := by
  classical
  exact L.countP (fun e => decide (e = d))

/-- Once corresponding trace families are expressed on the same closed-set
poset, equality of all their containment counts gives equality of the
multiplicities of the exact traces. -/
theorem trace_exact_counts (ground : List α) (hAll : ∀ i, i ∈ ground) (L K : List M.ClosedCode)
    (h : ∀ d, Balance.countAbove M.closedContains L d = Balance.countAbove M.closedContains K d) :
    ∀ d, M.exactTraceCount L d = M.exactTraceCount K d := by
  classical
  intro d
  have he := Balance.exact_counts_of_upper_counts M.closedContains (M.closedRank ground)
    M.closedContains_refl (M.closedRank_strict ground hAll) ground.length
    (fun _ => List.countP_le_length) L K h d
  have H (A : List M.ClosedCode) : @List.count _ (instBEqOfDecidableEq) d A = M.exactTraceCount A d := by
    unfold exactTraceCount
    rw [@List.count_eq_countP _ (instBEqOfDecidableEq) d A]
    apply List.countP_congr
    intro e _
    simp
  exact (H L).symm.trans (he.trans (H K))

end SteinerEPPA.System
