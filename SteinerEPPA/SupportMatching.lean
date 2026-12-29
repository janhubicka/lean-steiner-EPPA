import SteinerEPPA.TraceMatching
import SteinerEPPA.UniformEPPA

namespace SteinerEPPA.System

variable {α : Type u} (M : System α)

def supportCode (L : List M.ClosedCode) (x : α) (i : Fin L.length) : Bool :=
  !(L.get i).val x

theorem supportCode_iff (L : List M.ClosedCode) (x : α) (i : Fin L.length) :
    M.supportCode L x i = true ↔ support (M.closedListFamily L) x i := by
  simp [supportCode, support, closedListFamily]

noncomputable def unionCode (L : List M.ClosedCode) (D : M.ClosedCode) (i : Fin L.length) : Bool := by
  classical
  exact decide (∃ x, D.val x = true ∧ M.supportCode L x i = true)

theorem unionCode_iff (L : List M.ClosedCode) (D : M.ClosedCode) (i : Fin L.length) :
    M.unionCode L D i = true ↔ unionSupports (M.closedListFamily L) (fun x => D.val x = true) i := by
  simp [unionCode, unionSupports, M.supportCode_iff]

theorem supportCode_count (L : List M.ClosedCode) (x : α) :
    (List.finRange L.length).countP (M.supportCode L x) = M.supportCount L x := by
  unfold supportCount
  calc
    _ = ((List.finRange L.length).map L.get).countP (fun C => !C.val x) := by
      rw [List.countP_map]; rfl
    _ = _ := by rw [index_map_get]

theorem support_in_union_iff (L : List M.ClosedCode) (hAll : ∀ F, F ∈ L)
    (D : M.ClosedCode) (x : α) :
    (∀ i, M.supportCode L x i = true → M.unionCode L D i = true) ↔ D.val x = true := by
  have H := M.support_subset_iff_closure (M.closedListFamily L)
    (M.closedList_closed L) (M.closedList_intersection L hAll) (fun x => D.val x = true) x
  rw [M.closure_eq_of_closed D.property] at H
  exact (by
    simp only [M.supportCode_iff, M.unionCode_iff]
    exact H)

/-- The uniform hypergraph on the list positions, with edges precisely the
supports of vertices of the original Steiner system. -/
noncomputable def supportEdge (L : List M.ClosedCode) (k : Nat)
    (T : Parity.Candidate (List.finRange L.length) k) : Bool := by
  classical
  exact decide (∃ x, T.val = M.supportCode L x)

theorem supportEdge_iff (L : List M.ClosedCode) (k : Nat)
    (T : Parity.Candidate (List.finRange L.length) k) :
    M.supportEdge L k T = true ↔ ∃ x, T.val = M.supportCode L x := by
  simp [supportEdge]


namespace PartialAuto

variable {M} {D E H : M.ClosedCode}
variable (ground : List α) (hn : ground.Nodup) (hAll : ∀ x, x ∈ ground)
variable (L : List M.ClosedCode) (hbal : M.Balanced ground L)

theorem traceMatch_support (p : M.PartialAuto D E) (x : α) (hx : D.val x = true)
    (i : Fin L.length) :
    M.supportCode L (p.forward x) (p.traceMatch ground hn hAll L hbal i) = M.supportCode L x i := by
  have ht := congrArg (fun F : M.ClosedCode => F.val (p.forward x))
    (p.traceMatch_mem ground hn hAll L hbal i)
  rw [p.transport_at _ x hx] at ht
  change ((L.get (p.traceMatch ground hn hAll L hbal i)).val (p.forward x) && E.val (p.forward x)) =
    ((L.get i).val x && D.val x) at ht
  rw [p.maps x hx, hx, Bool.and_true, Bool.and_true] at ht
  exact congrArg Bool.not ht

theorem traceMatch_union (p : M.PartialAuto D E) (i : Fin L.length) :
    M.unionCode L E (p.traceMatch ground hn hAll L hbal i) = M.unionCode L D i := by
  apply Bool.eq_iff_iff.mpr
  simp only [unionCode, decide_eq_true_eq]
  constructor
  · rintro ⟨y, hy, hs⟩
    let x := p.backward y
    have hx := p.mapsBack y hy
    refine ⟨x, hx, ?_⟩
    have h := p.traceMatch_support ground hn hAll L hbal x hx i
    -- the inverse identifies the corresponding support
    rw [p.rightInv y hy] at h
    exact h.symm ▸ hs
  · rintro ⟨x, hx, hs⟩
    exact ⟨p.forward x, p.maps x hx, (p.traceMatch_support ground hn hAll L hbal x hx i).trans hs⟩

noncomputable def supportMap (p : M.PartialAuto D E) :
    Matching.PartialMap (M.unionCode L D) (M.unionCode L E) where
  forward := p.traceMatch ground hn hAll L hbal
  backward := p.symm.traceMatch ground hn hAll L hbal
  maps := fun i hi => (p.traceMatch_union ground hn hAll L hbal i).trans hi
  mapsBack := fun i hi => (p.symm.traceMatch_union ground hn hAll L hbal i).trans hi
  leftInv := fun i _ => p.traceMatch_inverse ground hn hAll L hbal i
  rightInv := fun i _ => p.symm.traceMatch_inverse ground hn hAll L hbal i

theorem supportMap_comp (p : M.PartialAuto D E) (q : M.PartialAuto E H) :
    (q.comp p).supportMap ground hn hAll L hbal =
      (q.supportMap ground hn hAll L hbal).comp (p.supportMap ground hn hAll L hbal) := by
  have hf : ((q.comp p).supportMap ground hn hAll L hbal).forward =
      ((q.supportMap ground hn hAll L hbal).comp (p.supportMap ground hn hAll L hbal)).forward :=
    funext (p.traceMatch_comp ground hn hAll L hbal q)
  have hb : ((q.comp p).supportMap ground hn hAll L hbal).backward =
      ((q.supportMap ground hn hAll L hbal).comp (p.supportMap ground hn hAll L hbal)).backward := by
    exact funext (q.symm.traceMatch_comp ground hn hAll L hbal p.symm)
  generalize he : (q.comp p).supportMap ground hn hAll L hbal = a at hf hb ⊢
  generalize he' : (q.supportMap ground hn hAll L hbal).comp (p.supportMap ground hn hAll L hbal) = b at hf hb ⊢
  cases a; cases b; cases hf; cases hb; rfl

/-- The matching sends the supports on a closed domain to the corresponding
supports on the range, and gives a partial isomorphism of the ordinary
uniform support hypergraph. -/
theorem supportMap_partialIso (p : M.PartialAuto D E) (k : Nat) (hL : ∀ F, F ∈ L) :
    Parity.PartialIso (List.finRange L.length) k (M.supportEdge L k)
      (p.supportMap ground hn hAll L hbal) := by
  intro T U hT hU
  let f := p.supportMap ground hn hAll L hbal
  have hUE : ∀ j, U.val j = true → M.unionCode L E j = true := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := (hU j).1 hj
    exact f.maps i (hT i hi)
  apply Bool.eq_iff_iff.mpr
  rw [M.supportEdge_iff, M.supportEdge_iff]
  constructor
  · rintro ⟨y, hy⟩
    have hyE : E.val y = true := (M.support_in_union_iff L hL E y).1 (by simpa only [hy] using hUE)
    let x := p.backward y
    have hxD := p.mapsBack y hyE
    refine ⟨x, funext fun i => Bool.eq_iff_iff.mpr ?_⟩
    have h := p.traceMatch_support ground hn hAll L hbal x hxD i
    change M.supportCode L (p.forward (p.backward y)) (f.forward i) = M.supportCode L x i at h
    rw [p.rightInv y hyE] at h
    constructor
    · intro hi
      have hh := (hU (f.forward i)).2 ⟨i, hi, rfl⟩
      rw [hy, h] at hh
      exact hh
    · intro hi
      have hh : U.val (f.forward i) = true := by rw [hy, h]; exact hi
      obtain ⟨j, hj, hj'⟩ := (hU (f.forward i)).1 hh
      have hinj : f.forward j = f.forward i → j = i := by
        intro he
        have hInv := congrArg (p.symm.traceMatch ground hn hAll L hbal) he
        exact (p.traceMatch_inverse ground hn hAll L hbal j).symm.trans
          (hInv.trans (p.traceMatch_inverse ground hn hAll L hbal i))
      exact hinj hj' ▸ hj
  · rintro ⟨x, hx⟩
    have hxD : D.val x = true := (M.support_in_union_iff L hL D x).1 (by simpa only [hx] using hT)
    refine ⟨p.forward x, funext fun j => Bool.eq_iff_iff.mpr ?_⟩
    constructor
    · intro hj
      obtain ⟨i, hi, hij⟩ := (hU j).1 hj
      rw [hx] at hi
      rw [← hij]
      exact (p.traceMatch_support ground hn hAll L hbal x hxD i).trans hi
    · intro hj
      let i := f.backward j
      have hij : f.forward i = j := p.symm.traceMatch_inverse ground hn hAll L hbal j
      have hi : T.val i = true := by
        rw [hx, ← p.traceMatch_support ground hn hAll L hbal x hxD i]
        change M.supportCode L (p.forward x) (f.forward i) = true
        rwa [hij]
      exact (hU j).2 ⟨i, hi, hij⟩


theorem supportMap_congr (p q : M.PartialAuto D E)
    (h : ∀ x, D.val x = true → p.forward x = q.forward x) :
    p.supportMap ground hn hAll L hbal = q.supportMap ground hn hAll L hbal := by
  have hf : (p.supportMap ground hn hAll L hbal).forward =
      (q.supportMap ground hn hAll L hbal).forward :=
    funext (p.traceMatch_congr ground hn hAll L hbal q h)
  have hb : (p.supportMap ground hn hAll L hbal).backward =
      (q.supportMap ground hn hAll L hbal).backward :=
    funext (p.symm.traceMatch_congr ground hn hAll L hbal q.symm (p.backward_congr q h))
  generalize he : p.supportMap ground hn hAll L hbal = a at hf hb ⊢
  generalize he' : q.supportMap ground hn hAll L hbal = b at hf hb ⊢
  cases a; cases b; cases hf; cases hb; rfl


end PartialAuto
end SteinerEPPA.System
