import SteinerEPPA.SmallCompletion
import SteinerEPPA.SizeArithmetic

namespace SteinerEPPA.FiniteSets

variable {α : Type u} [DecidableEq α]

theorem enumBool_length (L : List α) : (enumBool L).length = 2^L.length := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [enumBool,List.length_flatMap]
    change ((enumBool L).map (fun _ => 2)).sum = 2^(L.length+1)
    rw [show (fun _ : α → Bool => 2) = Function.const (α → Bool) 2 from rfl,
      List.map_const,List.sum_replicate_nat,ih,Nat.pow_succ]

theorem enumBool_off (L : List α) (f : α → Bool) (hf : f ∈ enumBool L) (a : α) (ha : a ∉ L) :
    f a = false := by
  induction L generalizing f with
  | nil =>
    simp [enumBool] at hf
    subst f
    rfl
  | cons x L ih =>
    obtain ⟨p,hp,hf⟩ := List.mem_flatMap.mp hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    have hax : a ≠ x := fun he => ha (List.mem_cons.mpr (Or.inl he))
    have ht : a ∉ L := fun ht => ha (List.mem_cons.mpr (Or.inr ht))
    rcases hf with rfl | rfl <;> simp [hax,ih p hp ht]

theorem enumBool_nodup (L : List α) (hL : L.Nodup) : (enumBool L).Nodup := by
  induction L with
  | nil => simp [enumBool]
  | cons x L ih =>
    obtain ⟨hx,hL'⟩ := List.nodup_cons.mp hL
    rw [enumBool]
    apply List.pairwise_flatMap.mpr
    constructor
    · intro p hp
      apply List.nodup_cons.mpr
      refine ⟨?_,by simp⟩
      intro he
      simp only [List.mem_singleton] at he
      have H := congrFun he x
      simp at H
    · have hP := ih hL'
      apply List.Pairwise.imp_of_mem (l := enumBool L) (R := fun p q => p ≠ q) _ hP
      intro p q hp hq hpq f hf g hg he
      apply hpq
      funext a
      by_cases ha : a = x
      · subst a
        rw [enumBool_off L p hp x hx,enumBool_off L q hq x hx]
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at hf hg
        rcases hf with rfl | rfl <;> rcases hg with rfl | rfl <;>
          have H := congrFun he a <;> simpa [ha] using H

/-- Count the Boolean functions enumerated with exactly k true bits. -/
theorem enumBool_choose (L : List α) (hn : L.Nodup) (k : Nat) :
    (enumBool L).countP (fun f => decide (L.countP f = k)) = SizeArithmetic.choose L.length k := by
  induction L generalizing k with
  | nil =>
    cases k <;> simp [enumBool,SizeArithmetic.choose]
  | cons x L ih =>
    obtain ⟨hx,hL⟩ := List.nodup_cons.mp hn
    have HL (f : α → Bool) (b : Bool) :
        L.countP (fun y => if y = x then b else f y) = L.countP f := by
      apply List.countP_congr
      intro a ha
      have he : a ≠ x := fun he => hx (he ▸ ha)
      simp [he]
    rw [enumBool,List.countP_flatMap]
    simp only [Function.comp_def,List.countP_cons,List.countP_nil,HL]
    cases k with
    | zero =>
      calc
        _ = ((enumBool L).map (fun f => if decide (L.countP f = 0) = true then 1 else 0)).sum := by
          apply congrArg List.sum
          apply List.map_congr_left
          intro f _
          simp
        _ = (enumBool L).countP (fun f => decide (L.countP f = 0)) := Counting.countP_sum_indicator _ _
        _ = _ := by rw [ih hL,SizeArithmetic.choose_zero,SizeArithmetic.choose_zero]
    | succ k =>
      calc
        _ = ((enumBool L).map (fun f =>
            (if decide (L.countP f = k) = true then 1 else 0) +
            (if decide (L.countP f = k+1) = true then 1 else 0))).sum := by
          apply congrArg List.sum
          apply List.map_congr_left
          intro f _
          simp
        _ = (enumBool L).countP (fun f => decide (L.countP f = k)) +
            (enumBool L).countP (fun f => decide (L.countP f = k+1)) := by
          rw [Counting.sum_map_add,Counting.countP_sum_indicator,Counting.countP_sum_indicator]
        _ = _ := by rw [ih hL,ih hL,List.length_cons,SizeArithmetic.choose]

/-- Deduplication does nothing to a list already without repetitions. -/
theorem dedup_eq_of_nodup (L : List α) (h : L.Nodup) : dedup L = L := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    obtain ⟨ha,hL⟩ := List.nodup_cons.mp h
    rw [dedup,ih hL]
    simp [ha]

end SteinerEPPA.FiniteSets

namespace SteinerEPPA.Parity

variable {α : Type u}

theorem candidateEnum_nodup (ground : List α) (k : Nat) :
    (candidateEnum ground k).Nodup := by
  classical
  exact FiniteSets.dedup_nodup _

/-- There are exactly choose(m,k) candidates, using the actual finite
enumeration in the valuation development. -/
theorem candidateEnum_length (ground : List α) (k : Nat) (hn : ground.Nodup) :
    (candidateEnum ground k).length = SizeArithmetic.choose ground.length k := by
  classical
  unfold candidateEnum
  let f : (α → Bool) → Option (Candidate ground k) :=
    fun p => if h : ground.countP p = k then some ⟨p,h⟩ else none
  change (FiniteSets.dedup ((FiniteSets.enumBool ground).filterMap f)).length = _
  have H : ((FiniteSets.enumBool ground).filterMap f).Nodup := by
    apply List.Pairwise.filterMap f _ (FiniteSets.enumBool_nodup ground hn)
    intro a b hab X hX Y hY he
    apply hab
    subst Y
    have H (g : α → Bool) (Z : Candidate ground k) (hg : f g = some Z) : g = Z.val := by
      unfold f at hg
      split at hg
      · exact congrArg Subtype.val (Option.some.inj hg)
      · contradiction
    exact (H a X hX).trans (H b X hY).symm
  rw [FiniteSets.dedup_eq_of_nodup _ H,List.length_filterMap_eq_countP]
  have H' : (fun a => (f a).isSome) = (fun a => decide (ground.countP a = k)) := by
    funext a
    by_cases h : ground.countP a = k <;> simp [f,h]
  rw [H',FiniteSets.enumBool_choose ground hn]

variable {κ : Type v} (member : α → κ → Bool)

theorem codeCoordEnum_length (ground : List α) (candidates : List κ) :
    (codeCoordEnum member ground candidates).length =
      1 + ground.length + (ground.map (fun i => candidates.countP (member i))).sum := by
  unfold codeCoordEnum
  rw [List.length_append,List.length_cons,List.length_map,List.length_flatMap]
  have he (i : α) :
      (candidates.filterMap (fun T => if h : member i T = true then
        some (some (.inr ⟨i,⟨T,h⟩⟩) : CodeCoord member) else none)).length =
        candidates.countP (member i) := by
    rw [List.length_filterMap_eq_countP]
    apply List.countP_congr
    intro T _
    by_cases h : member i T = true <;> simp [h]
  rw [show (fun i => _) = (fun i => candidates.countP (member i)) from funext he]
  omega

end SteinerEPPA.Parity

namespace SteinerEPPA.Cameron
variable {α : Type u}

/-- The product's enumeration omits at least the all-zero vector. -/
theorem pointEnum_length_bound (ground : List α) (hAll : ∀ a, a ∈ ground) :
    (pointEnum ground).length ≤ 2^ground.length - 1 := by
  classical
  unfold pointEnum
  rw [List.length_filterMap_eq_countP]
  let L := FiniteSets.enumBool ground
  let p : (α → Bool) → Bool := fun f => decide (f ≠ zero)
  have he : (fun f : α → Bool => (if h : f ≠ zero then some (⟨f,h⟩ : Point α) else none).isSome) = p := by
    funext f
    by_cases h : f = zero <;> simp [p,h]
  rw [he]
  have H : L.countP p ≠ L.length := by
    intro h
    have H' := (List.countP_eq_length.mp h) zero (FiniteSets.enumBool_complete ground hAll zero)
    simp [p] at H'
  have H' := List.countP_le_length (l := L) (p := p)
  change L.countP p ≤ 2^ground.length - 1
  have HL : L.length = 2^ground.length := FiniteSets.enumBool_length ground
  omega

end SteinerEPPA.Cameron

namespace SteinerEPPA.SizeArithmetic

theorem choose_incidence (m k : Nat) :
    (k+1)*choose (m+1) (k+1) = (m+1)*choose m k := by
  induction m generalizing k with
  | zero =>
    cases k with
    | zero => decide
    | succ k =>
      rw [choose_outside 1 (k+2) (by omega),choose_outside 0 (k+1) (by omega)]
      simp
  | succ m ih =>
    cases k with
    | zero => simp [choose_one,choose_zero]
    | succ k =>
      have H := ih k
      have H' := ih (k+1)
      change (k+2)*choose (m+2) (k+2) = (m+2)*choose (m+1) (k+1)
      rw [show choose (m+2) (k+2) = choose (m+1) (k+1)+choose (m+1) (k+2) from rfl,
        Nat.mul_add]
      have H'' : (k+2)*choose (m+1) (k+1) =
          (k+1)*choose (m+1) (k+1)+choose (m+1) (k+1) := by
        rw [show k+2=k+1+1 by omega,Nat.add_mul,Nat.one_mul]
      rw [H'',H,H']
      calc
        _ = (m+1)*choose m k + (m+1)*choose m (k+1) + choose (m+1) (k+1) := by ac_rfl
        _ = _ := by
          rw [← Nat.mul_add,← show choose (m+1) (k+1) = choose m k + choose m (k+1) from rfl,
            show m+2=m+1+1 by omega]
          simp only [Nat.add_mul,Nat.one_mul]

end SteinerEPPA.SizeArithmetic

namespace SteinerEPPA.Parity

variable {α : Type u}

theorem candidateEnum_incident_equal (ground : List α) (k : Nat) (hn : ground.Nodup)
    (hAll : ∀ i, i ∈ ground) (i j : α) :
    (candidateEnum ground k).countP (incidence ground k i) =
      (candidateEnum ground k).countP (incidence ground k j) := by
  let p := Permutation.exchange i j
  let s := candidateRelabel ground k hn hAll p
  let C := candidateEnum ground k
  have H := (s.candidate.map_ground_perm C (candidateEnum_nodup ground k)
    (candidateEnum_complete ground k hAll)).countP_eq (incidence ground k j)
  rw [List.countP_map] at H
  have hj : s.point.forward i = j := Permutation.exchange_left i j
  have he : (incidence ground k j) ∘ s.candidate.forward = incidence ground k i := by
    funext T
    change incidence ground k j (s.candidate.forward T) = incidence ground k i T
    rw [← hj,s.incidence]
  rwa [he] at H

/-- Each ground fibre has exactly binomial(m-1,k-1) valuation bits. -/
theorem candidateEnum_incident_count (ground : List α) (k : Nat) (hn : ground.Nodup)
    (hAll : ∀ i, i ∈ ground) (hk : 0 < k) (i : α) :
    (candidateEnum ground k).countP (incidence ground k i) =
      SizeArithmetic.choose (ground.length-1) (k-1) := by
  let C := candidateEnum ground k
  let r := C.countP (incidence ground k i)
  have he : (fun j => C.countP (incidence ground k j)) = Function.const α r :=
    funext (fun j => candidateEnum_incident_equal ground k hn hAll j i)
  have hf : (fun T : Candidate ground k => ground.countP (fun x => incidence ground k x T)) =
      Function.const (Candidate ground k) k := funext (fun T => T.property)
  have H := Counting.incidence_sum C ground (incidence ground k)
  rw [hf,he,List.map_const,List.map_const,List.sum_replicate_nat,List.sum_replicate_nat,
    candidateEnum_length ground k hn] at H
  have hm : 0 < ground.length := List.length_pos_of_mem (hAll i)
  have H' := SizeArithmetic.choose_incidence (ground.length-1) (k-1)
  rw [show ground.length-1+1=ground.length by omega,show k-1+1=k by omega] at H'
  have H'' : ground.length*r = ground.length*SizeArithmetic.choose (ground.length-1) (k-1) := by
    rw [← H',Nat.mul_comm k,H]
  exact Nat.eq_of_mul_eq_mul_left hm H''

end SteinerEPPA.Parity

namespace SteinerEPPA.System.Prepared

open Parity

variable {α : Type u} {M : System α} (d : M.Prepared)

/-- The product order bound, assuming the common incident-candidate count r.
There is an actual exhaustive list of its points of this length or less. -/
theorem smallSystem_order_bound (r : Nat)
    (hr : ∀ i : d.I, (candidateEnum d.indices d.k).countP (incidence d.indices d.k i) = r) :
    ∃ L : List d.SmallPoint, (∀ x, x ∈ L) ∧
      L.length ≤ (2^(1+d.closedList.length*(1+r))-1)^2 := by
  let G := codeCoordEnum (incidence d.indices d.k) d.indices (candidateEnum d.indices d.k)
  have hG := codeCoordEnum_complete (incidence d.indices d.k) d.indices (candidateEnum d.indices d.k)
    d.indices_all (candidateEnum_complete _ _ d.indices_all)
  have hGlen : G.length = 1+d.closedList.length*(1+r) := by
    change (codeCoordEnum _ _ _).length = _
    rw [codeCoordEnum_length]
    have he : (fun i : d.I => (candidateEnum d.indices d.k).countP (incidence d.indices d.k i)) =
        Function.const d.I r := funext hr
    rw [he,List.map_const,List.sum_replicate_nat]
    simp only [indices,List.length_finRange,Nat.mul_add,Nat.mul_one]
    omega
  let P := Cameron.pointEnum G
  have hP := Cameron.pointEnum_complete G hG
  have hPlen : P.length ≤ 2^(1+d.closedList.length*(1+r))-1 := by
    have H := Cameron.pointEnum_length_bound G hG
    rwa [hGlen] at H
  refine ⟨P.flatMap (fun a => P.map (fun b => (a,b))),?_,?_⟩
  · rintro ⟨a,b⟩
    exact List.mem_flatMap.mpr ⟨a,hP a,List.mem_map.mpr ⟨b,hP b,rfl⟩⟩
  · rw [List.length_flatMap]
    simp only [List.length_map]
    rw [show (fun _ : Cameron.Point d.SmallCoord => P.length) = Function.const _ P.length from rfl,
      List.map_const,List.sum_replicate_nat,Nat.pow_succ,Nat.pow_one]
    exact Nat.mul_le_mul hPlen hPlen

/-- The order bound of the concrete product in terms of the exact
binomial dimension from the paper. -/
theorem smallSystem_binomial_order_bound :
    let r := SizeArithmetic.choose (d.closedList.length-1) (d.k-1)
    ∃ L : List d.SmallPoint, (∀ x, x ∈ L) ∧
      L.length ≤ (2^(1+d.closedList.length*(1+r))-1)^2 := by
  apply d.smallSystem_order_bound
  intro i
  simpa only [indices,List.length_finRange] using
    candidateEnum_incident_count d.indices d.k d.indices_nodup d.indices_all d.k_pos i

/-- The arithmetic N^4 estimate is now connected to the genuine smaller
complete product. N here is the displayed ordinary valuation formula;
identifying it with the actual cardinality remains a separate theorem. -/
theorem smallSystem_formula_order_bound (hm : 5 ≤ d.closedList.length)
    (hk : d.k < d.closedList.length) (hmajority : d.closedList.length < 2*d.k) :
    let m := d.closedList.length
    let r := SizeArithmetic.choose (m-1) (d.k-1)
    let N := SizeArithmetic.choose m d.k * 2^(d.k*r-1)
    ∃ L : List d.SmallPoint, (∀ x, x ∈ L) ∧ L.length < N^4 := by
  obtain ⟨L,hL,horder⟩ := d.smallSystem_binomial_order_bound
  exact ⟨L,hL,Nat.lt_of_le_of_lt horder (SizeArithmetic.smaller_formula_bound _ _ hm hk hmajority)⟩

end SteinerEPPA.System.Prepared
