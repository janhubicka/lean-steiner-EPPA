import SteinerEPPA.ListBounds

namespace SteinerEPPA.System

variable {α : Type u} (M : System α)

def fullCode : M.ClosedCode := ⟨fun _ => true, by simp [Closed]⟩

theorem full_rank (ground : List α) : M.closedRank ground M.fullCode = ground.length := by
  simp [closedRank,fullCode]

theorem contains_full (D : M.ClosedCode) : M.closedContains D M.fullCode = true :=
  (M.closedContains_iff _ _).2 (fun _ _ => rfl)

theorem full_contains_iff (D : M.ClosedCode) : M.closedContains M.fullCode D = true ↔ D = M.fullCode := by
  constructor
  · intro h
    apply Subtype.ext
    funext x
    exact (M.closedContains_iff _ _).1 h x rfl
  · rintro rfl; exact M.closedContains_refl _

theorem balancedList_all (ground : List α) (hAll : ∀ x, x ∈ ground) (D : M.ClosedCode) :
    D ∈ M.balancedList ground :=
  Balance.mem_balanceDown M.closedContains (M.closedRank ground) _ _ _ _
    (M.closedCodeEnum_complete ground hAll D) List.countP_le_length

theorem balancedList_equal (ground : List α) (hAll : ∀ x, x ∈ ground) :
    M.Balanced ground (M.balancedList ground) := by
  intro D E he
  exact Balance.balanceDown_balanced M.closedContains (M.closedRank ground)
    (M.closedRank_mono ground) (M.closedRank_eq ground hAll) M.closedContains_refl
    (M.closedCodeEnum ground) (M.closedCodeEnum_nodup ground) ground.length [] D E
    (M.closedCodeEnum_complete ground hAll D) (M.closedCodeEnum_complete ground hAll E)
    he List.countP_le_length

theorem maxCount_empty {β : Type v} (R : β → β → Bool) (rank : β → Nat) (all : List β) (r : Nat) :
    Balance.maxCount R rank [] r all = 0 := by
  induction all with
  | nil => rfl
  | cons d ds ih => simp [Balance.maxCount,Balance.countAbove,ih]

theorem balancedList_full_upper (ground : List α) (hAll : ∀ x, x ∈ ground) :
    Balance.countAbove M.closedContains (M.balancedList ground) M.fullCode = 1 := by
  have H := Balance.countAbove_step_same M.closedContains (M.closedRank ground)
    (M.closedRank_eq ground hAll) M.closedContains_refl
    (M.closedCodeEnum ground) [] ground.length M.fullCode (M.closedCodeEnum_nodup ground)
    (M.closedCodeEnum_complete ground hAll M.fullCode) (M.full_rank ground)
  rw [maxCount_empty] at H
  unfold balancedList
  generalize he : ground.length = n at H ⊢
  cases n with
  | zero => exact H
  | succ n =>
    rw [Balance.balanceDown, Balance.countAbove_balanceDown_higher M.closedContains
      (M.closedRank ground) (M.closedRank_mono ground) _ n _ M.fullCode (by rw [M.full_rank,he]; omega)]
    exact H

noncomputable def codeEq (D E : M.ClosedCode) : Bool := by
  classical
  exact decide (D = E)

theorem codeEq_iff (D E : M.ClosedCode) : M.codeEq D E = true ↔ D = E := by
  classical
  simp [codeEq]


theorem balancedList_full_count (ground : List α) (hAll : ∀ x, x ∈ ground) :
    (M.balancedList ground).countP (fun D => M.codeEq D M.fullCode) = 1 := by
  classical
  have H : (M.balancedList ground).countP (fun D => M.codeEq D M.fullCode) =
    Balance.countAbove M.closedContains (M.balancedList ground) M.fullCode := by
    apply List.countP_congr
    intro D _
    simp [M.full_contains_iff,M.codeEq_iff]
  rw [H,M.balancedList_full_upper ground hAll]

theorem singleton_injective : Function.Injective M.singletonCode := by
  classical
  intro x y he
  have H := congrArg Subtype.val he
  have he' := congrFun H x
  simpa [singletonCode] using he'.symm

theorem balancedList_min_length (ground : List α) (hn : ground.Nodup) (hAll : ∀ x, x ∈ ground)
    (hn2 : 2 ≤ ground.length) : ground.length+2 ≤ (M.balancedList ground).length := by
  have hmap : (ground.map M.singletonCode).Nodup :=
    List.Pairwise.map _ (fun a b he he' => he (M.singleton_injective he')) hn
  let K := M.emptyCode :: M.fullCode :: ground.map M.singletonCode
  have hef : M.emptyCode ≠ M.fullCode := by
    intro he
    have H := congrArg (M.closedRank ground) he
    rw [M.empty_rank,M.full_rank] at H
    omega
  have hsing (D : M.ClosedCode) (hD : D ∈ ground.map M.singletonCode) :
      M.closedRank ground D = 1 := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hD
    exact M.singletonCode_rank ground hn x hx
  have hK : K.Nodup := by
    apply List.nodup_cons.mpr
    refine ⟨?_,List.nodup_cons.mpr ⟨?_,hmap⟩⟩
    · intro he
      rcases List.mem_cons.mp he with he | he
      · exact hef he
      · have H := hsing _ he
        rw [M.empty_rank] at H
        omega
    · intro he
      have H := hsing _ he
      rw [M.full_rank] at H
      omega
  have H := hK.length_le_of_subset (show K ⊆ M.balancedList ground from
    fun {d} _ => M.balancedList_all ground hAll d)
  simpa [K,Nat.add_assoc] using H

theorem supportCount_complement (L : List M.ClosedCode) (x : α) :
    L.countP (fun d => d.val x) + M.supportCount L x = L.length := by
  have H := List.length_eq_countP_add_countP (fun d : M.ClosedCode => d.val x) (l := L)
  have he : L.countP (fun d : M.ClosedCode => decide ¬d.val x = true) = M.supportCount L x := by
    apply List.countP_congr
    intro d _
    cases d.val x <;> decide
  rw [he] at H
  exact H.symm

theorem sum_map_eq_mul {β : Type v} (L : List β) (f : β → Nat) (c : Nat)
    (h : ∀ d ∈ L, f d = c) : (L.map f).sum = L.length*c := by
  induction L with
  | nil => simp
  | cons d ds ih =>
    rw [List.map_cons,List.sum_cons,ih (fun d hd => h d (List.mem_cons_of_mem _ hd)),
      h d (List.mem_cons_self ..),List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_comm]

/-- Sum of the sizes of all closed sets in the balanced list, by counting
their incidences at each original vertex. -/
theorem balancedList_incidence_sum (ground : List α) (hn : ground.Nodup) (hAll : ∀ x, x ∈ ground)
    (x₀ : α) :
    ((M.balancedList ground).map (M.closedRank ground)).sum =
      ground.length * ((M.balancedList ground).length - M.supportCount (M.balancedList ground) x₀) := by
  classical
  have H := Counting.incidence_sum (M.balancedList ground) ground (fun x d => d.val x)
  change ((M.balancedList ground).map (M.closedRank ground)).sum = _ at H
  rw [H]
  apply sum_map_eq_mul
  intro x _
  have hx := M.supportCount_complement (M.balancedList ground) x
  rw [M.supportCount_eq ground hn hAll _ (M.balancedList_equal ground hAll) x x₀] at hx
  omega

/-- All proper closed subsets of a complete system have at most
(n-1)/2 vertices. -/
theorem proper_rank_le (ground : List α) (hn : ground.Nodup) (hAll : ∀ x, x ∈ ground)
    (hM : M.Complete) (D : M.ClosedCode) (hne : D ≠ M.fullCode) :
    2*M.closedRank ground D ≤ ground.length-1 := by
  have H := M.closed_growth ground hn hAll hM D M.fullCode (M.contains_full D) hne
  rw [M.full_rank] at H
  omega

/-- Sum the cardinality bound, accounting separately for the full and
empty closed sets. The list is allowed repeated entries. -/
theorem rank_sum_upper (ground : List α) (hn : ground.Nodup) (hAll : ∀ x, x ∈ ground)
    (hM : M.Complete) (hn2 : 2 ≤ ground.length) (L : List M.ClosedCode) :
    2*(L.map (M.closedRank ground)).sum + (ground.length-1)*L.countP (fun D => M.codeEq D M.emptyCode) ≤
      (ground.length-1)*L.length + (ground.length+1)*L.countP (fun D => M.codeEq D M.fullCode) := by
  classical
  induction L with
  | nil => simp
  | cons D L ih =>
    have he (h : D = M.emptyCode) : D ≠ M.fullCode := by
      intro hf
      have h := congrArg (M.closedRank ground) (h.symm.trans hf)
      rw [M.empty_rank,M.full_rank] at h
      omega
    simp only [List.map_cons,List.sum_cons,Nat.mul_add,List.length_cons,Nat.mul_one,List.countP_cons,M.codeEq_iff]
    by_cases hD : D = M.fullCode
    · have hnot : D ≠ M.emptyCode := fun h => he h hD
      rw [ite_eq_left hD,ite_eq_right hnot,Nat.mul_zero,Nat.add_zero,Nat.mul_one,hD,M.full_rank]
      omega
    · by_cases hE : D = M.emptyCode
      · rw [ite_eq_right hD,ite_eq_left hE,Nat.mul_zero,Nat.add_zero,Nat.mul_one,hE,M.empty_rank]
        omega
      · rw [ite_eq_right hD,ite_eq_right hE,Nat.mul_zero,Nat.add_zero]
        have hr := M.proper_rank_le ground hn hAll hM D hD
        omega

/-- The incidence estimate used in the smaller-witness bound:
the common support size is strictly more than half of the list length. -/
theorem balancedList_support_majority (ground : List α) (hn : ground.Nodup) (hAll : ∀ x, x ∈ ground)
    (hM : M.Complete) (hn3 : 3 ≤ ground.length) (x₀ : α) :
    (M.balancedList ground).length < 2*M.supportCount (M.balancedList ground) x₀ := by
  classical
  let L := M.balancedList ground
  let n := ground.length
  let m := L.length
  let k := M.supportCount L x₀
  have hm := M.balancedList_min_length ground hn hAll (by omega)
  change n+2 ≤ m at hm
  have hk : k ≤ m := List.countP_le_length
  have hcount := M.balancedList_full_count ground hAll
  have hempty : 0 < L.countP (fun D => M.codeEq D M.emptyCode) :=
    List.countP_pos_iff.mpr ⟨M.emptyCode,M.balancedList_all ground hAll M.emptyCode,(M.codeEq_iff _ _).2 rfl⟩
  have H := M.rank_sum_upper ground hn hAll hM (by omega) L
  change 2*(L.map (M.closedRank ground)).sum + (n-1)*L.countP (fun D => M.codeEq D M.emptyCode) ≤
    (n-1)*m + (n+1)*L.countP (fun D => M.codeEq D M.fullCode) at H
  have hSum := M.balancedList_incidence_sum ground hn hAll x₀
  change (L.map (M.closedRank ground)).sum = n*(m-k) at hSum
  rw [hSum,show L.countP (fun D => M.codeEq D M.fullCode) = 1 from hcount,Nat.mul_one] at H
  have he := Nat.mul_le_mul_left (n-1) (show 1 ≤ L.countP (fun D => M.codeEq D M.emptyCode) by omega)
  rw [Nat.mul_one] at he
  have H' : 2*(n*(m-k)) + (n-1) ≤ (n-1)*m+(n+1) := by omega
  -- Clear the subtractions using the already established nonnegativity.
  have hmEq : n*m = n*(m-k)+n*k := by
    rw [← Nat.mul_add,Nat.sub_add_cancel hk]
  have hnEq : n*m = (n-1)*m+m := by
    calc
      _ = ((n-1)+1)*m := by rw [Nat.sub_add_cancel (by omega : 1 ≤ n)]
      _ = _ := by rw [Nat.add_mul,Nat.one_mul]
  have H'' : n*m < n*(2*k) := by
    rw [← Nat.mul_assoc,Nat.mul_comm n 2,Nat.mul_assoc]
    omega
  exact Nat.lt_of_mul_lt_mul_left H''

theorem balancedList_support_lt_length (ground : List α) (hAll : ∀ x, x ∈ ground) (x₀ : α) :
    M.supportCount (M.balancedList ground) x₀ < (M.balancedList ground).length := by
  let L := M.balancedList ground
  have h : 0 < L.countP (fun D => D.val x₀) :=
    List.countP_pos_iff.mpr ⟨M.fullCode,M.balancedList_all ground hAll M.fullCode,rfl⟩
  have H := M.supportCount_complement L x₀
  change M.supportCount L x₀ < L.length
  omega

end SteinerEPPA.System
