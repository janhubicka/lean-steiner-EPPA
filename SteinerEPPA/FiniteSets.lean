import SteinerEPPA.Supports
import SteinerEPPA.Balance

namespace SteinerEPPA
namespace FiniteSets

variable {α : Type u}

/-- Exhaustive enumeration of Boolean-valued subsets of a finite ground list.
Both choices at each coordinate are kept, regardless of earlier choices. -/
def enumBool [DecidableEq α] : List α → List (α → Bool)
  | [] => [fun _ => false]
  | x :: xs => (enumBool xs).flatMap (fun p =>
      [fun y => if y = x then false else p y, fun y => if y = x then true else p y])

theorem enumBool_agrees [DecidableEq α] (ground : List α) (p : α → Bool) :
    ∃ q ∈ enumBool ground, ∀ x ∈ ground, q x = p x := by
  induction ground with
  | nil => exact ⟨fun _ => false, by simp [enumBool], by simp⟩
  | cons x xs ih =>
    obtain ⟨q, hq, hag⟩ := ih
    let r := fun y => if y = x then p x else q y
    refine ⟨r, ?_, ?_⟩
    · apply List.mem_flatMap.mpr
      refine ⟨q, hq, ?_⟩
      cases hpx : p x <;> simp [r, hpx]
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · simp [r]
      · by_cases h : y = x
        · simp [r, h]
        · simp [r, h, hag y hy]

theorem enumBool_complete [DecidableEq α] (ground : List α) (hAll : ∀ x, x ∈ ground)
    (p : α → Bool) : p ∈ enumBool ground := by
  obtain ⟨q, hq, h⟩ := enumBool_agrees ground p
  have : q = p := funext (fun x => h x (hAll x))
  exact this ▸ hq

/-- Remove duplicate entries without losing any of the represented elements. -/
def dedup [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs => if x ∈ dedup xs then dedup xs else x :: dedup xs

theorem mem_dedup [DecidableEq α] (L : List α) (x : α) : x ∈ dedup L ↔ x ∈ L := by
  induction L with
  | nil => simp [dedup]
  | cons y ys ih =>
    rw [dedup]
    split
    · rename_i h
      rw [ih, List.mem_cons]
      constructor
      · exact Or.inr
      · intro H
        rcases H with rfl | hm
        · exact ih.mp h
        · exact hm
    · simp [ih]

theorem dedup_nodup [DecidableEq α] (L : List α) : (dedup L).Nodup := by
  induction L with
  | nil => simp [dedup]
  | cons x xs ih =>
    rw [dedup]
    split
    · exact ih
    · exact List.nodup_cons.mpr ⟨by assumption, ih⟩

/-- If one Boolean subset is included in another and their counts agree,
then they agree on the full ground list. -/
theorem count_eq_of_subset (ground : List α) (p q : α → Bool)
    (h : ∀ x ∈ ground, p x = true → q x = true)
    (he : ground.countP p = ground.countP q) :
    ∀ x ∈ ground, p x = q x := by
  have hf : ground.filter p = (ground.filter q).filter p := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro x hx
    cases hp : p x with
    | false => simp
    | true => simp [h x hx hp]
  have hs : (ground.filter p).Sublist (ground.filter q) := by
    rw [hf]
    exact List.filter_sublist
  have hl : (ground.filter p).length = (ground.filter q).length := by
    simpa only [List.countP_eq_length_filter] using he
  have heq := hs.eq_of_length hl
  intro x hx
  have hh : p x = true ↔ q x = true := by
    have H : x ∈ ground.filter p ↔ x ∈ ground.filter q := by rw [heq]
    simpa only [List.mem_filter, hx, true_and] using H
  cases hp : p x <;> cases hq : q x <;> simp_all

end FiniteSets

namespace System

variable {α : Type u} (M : System α)

/-- A closed subset in Boolean coordinates. -/
abbrev ClosedCode := {p : α → Bool // M.Closed (fun x => p x = true)}

noncomputable def closedCodeEnum (ground : List α) : List M.ClosedCode := by
  classical
  exact FiniteSets.dedup ((FiniteSets.enumBool ground).filterMap
    (fun p => if h : M.Closed (fun x => p x = true) then some ⟨p,h⟩ else none))

theorem closedCodeEnum_nodup (ground : List α) : (M.closedCodeEnum ground).Nodup := by
  classical
  exact FiniteSets.dedup_nodup _

theorem closedCodeEnum_complete (ground : List α) (hAll : ∀ x, x ∈ ground)
    (d : M.ClosedCode) : d ∈ M.closedCodeEnum ground := by
  classical
  unfold closedCodeEnum
  apply (FiniteSets.mem_dedup _ _).2
  apply List.mem_filterMap.mpr
  refine ⟨d.val, FiniteSets.enumBool_complete ground hAll d.val, ?_⟩
  simp [d.property]

def closedRank (ground : List α) (d : M.ClosedCode) : Nat := ground.countP d.val

noncomputable def closedContains (d e : M.ClosedCode) : Bool := by
  classical
  exact decide (∀ x, d.val x = true → e.val x = true)

theorem closedContains_iff (d e : M.ClosedCode) : M.closedContains d e = true ↔
    ∀ x, d.val x = true → e.val x = true := by
  simp [closedContains]

theorem closedContains_refl (d : M.ClosedCode) : M.closedContains d d = true := by
  exact (M.closedContains_iff d d).2 (fun _ h => h)

theorem closedRank_mono (ground : List α) (d e : M.ClosedCode)
    (h : M.closedContains d e = true) : M.closedRank ground d ≤ M.closedRank ground e :=
  List.countP_mono_left (fun x _ hx => (M.closedContains_iff d e).1 h x hx)

theorem closedRank_eq (ground : List α) (hAll : ∀ x, x ∈ ground) (d e : M.ClosedCode)
    (h : M.closedContains d e = true) (hr : M.closedRank ground d = M.closedRank ground e) : d = e := by
  apply Subtype.ext
  funext x
  exact FiniteSets.count_eq_of_subset ground d.val e.val
    (fun y _ hy => (M.closedContains_iff d e).1 h y hy) hr x (hAll x)

/-- The balanced closed-set list exists on an arbitrary finite ground.
The algorithm is exactly the descending-rank, maximum-plus-one process. -/
theorem exists_balanced_closed_list (ground : List α) (hAll : ∀ x, x ∈ ground) :
    ∃ L : List M.ClosedCode, (∀ d, d ∈ L) ∧
      ∀ d e, M.closedRank ground d = M.closedRank ground e →
        Balance.countAbove M.closedContains L d = Balance.countAbove M.closedContains L e := by
  exact Balance.exists_balanced_list M.closedContains (M.closedRank ground)
    (M.closedRank_mono ground) (M.closedRank_eq ground hAll) M.closedContains_refl
    (M.closedCodeEnum ground) (M.closedCodeEnum_nodup ground)
    (M.closedCodeEnum_complete ground hAll) ground.length (fun _ => List.countP_le_length)

/-- Interpret the repeated closed-set list as the indexed family C_i. -/
def closedListFamily (L : List M.ClosedCode) (i : Fin L.length) : Subset α :=
  fun x => (L.get i).val x = true

theorem closedList_closed (L : List M.ClosedCode) (i : Fin L.length) :
    M.Closed (M.closedListFamily L i) := (L.get i).property

theorem closedList_intersection (L : List M.ClosedCode) (hAll : ∀ d, d ∈ L) :
    M.IntersectionRepresentation (M.closedListFamily L) := by
  classical
  intro D hD
  let d : M.ClosedCode := ⟨fun x => decide (D x), by simpa using hD⟩
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp (hAll d)
  refine ⟨fun j => j = i, ?_⟩
  intro x
  constructor
  · intro hx j hj
    subst j
    change (L.get i).val x = true
    rw [hi]
    exact decide_eq_true hx
  · intro h
    have hx := h i rfl
    change (L.get i).val x = true at hx
    rw [hi] at hx
    exact of_decide_eq_true hx

noncomputable def singletonCode (x : α) : M.ClosedCode := by
  classical
  exact ⟨fun y => decide (y = x), by simpa using M.singleton_closed x⟩

theorem singletonCode_rank (ground : List α) (hn : ground.Nodup) (x : α)
    (hx : x ∈ ground) : M.closedRank ground (M.singletonCode x) = 1 := by
  classical
  have H := hn.count_of_mem hx
  rw [List.count_eq_countP] at H
  unfold closedRank
  rw [← H]
  apply List.countP_congr
  intro y _
  simp [singletonCode]

theorem singletonCode_contains (x : α) (d : M.ClosedCode) :
    M.closedContains (M.singletonCode x) d = d.val x := by
  classical
  have H : M.closedContains (M.singletonCode x) d = true ↔ d.val x = true := by
    rw [M.closedContains_iff]
    constructor
    · intro h
      apply h x
      simp [singletonCode]
    · intro h y hy
      have he : y = x := by simpa [singletonCode] using hy
      exact he ▸ h
  cases h₁ : M.closedContains (M.singletonCode x) d <;> cases h₂ : d.val x <;> simp_all

/-- Cardinality of the support X_x, counting repeated list positions. -/
def supportCount (L : List M.ClosedCode) (x : α) : Nat := L.countP (fun d => !d.val x)

theorem supportCount_eq (ground : List α) (hn : ground.Nodup) (hAll : ∀ x, x ∈ ground)
    (L : List M.ClosedCode)
    (hbal : ∀ d e, M.closedRank ground d = M.closedRank ground e →
      Balance.countAbove M.closedContains L d = Balance.countAbove M.closedContains L e)
    (x y : α) : M.supportCount L x = M.supportCount L y := by
  have hc := hbal (M.singletonCode x) (M.singletonCode y)
    ((M.singletonCode_rank ground hn x (hAll x)).trans (M.singletonCode_rank ground hn y (hAll y)).symm)
  unfold Balance.countAbove at hc
  have hc' (z : α) : L.countP (M.closedContains (M.singletonCode z)) = L.countP (fun d => d.val z) := by
    apply List.countP_congr
    intro d _
    rw [M.singletonCode_contains z d]
  rw [hc', hc'] at hc
  have hx := List.length_eq_countP_add_countP (fun d : M.ClosedCode => d.val x) (l := L)
  have hy := List.length_eq_countP_add_countP (fun d : M.ClosedCode => d.val y) (l := L)
  have hcomp (z : α) : L.countP (fun d : M.ClosedCode => decide ¬ d.val z = true) = M.supportCount L z := by
    apply List.countP_congr
    intro d _
    cases d.val z <;> decide
  rw [hcomp] at hx hy
  omega

/-- The nonempty support has positive cardinality in the repeated list. -/
theorem supportCount_pos (L : List M.ClosedCode) (hAll : ∀ d, d ∈ L) (x : α) :
    0 < M.supportCount L x := by
  obtain ⟨i, hi⟩ := M.support_nonempty (M.closedListFamily L)
    (M.closedList_closed L) (M.closedList_intersection L hAll) x
  apply List.countP_pos_iff.mpr
  refine ⟨L.get i, List.get_mem L i, ?_⟩
  change ¬ (L.get i).val x = true at hi
  cases h : (L.get i).val x <;> simp_all

end System
end SteinerEPPA
