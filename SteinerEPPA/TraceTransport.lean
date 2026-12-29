import SteinerEPPA.TraceCounts
import SteinerEPPA.Matching

namespace SteinerEPPA.System

variable {α : Type u} (M : System α)

/-- A partial automorphism between closed domains, with inverse and
preservation/reflection on the domain. -/
structure PartialAuto (D E : M.ClosedCode) extends Matching.PartialMap D.val E.val where
  edge_iff : ∀ a b c, D.val a = true → D.val b = true → D.val c = true →
    (M.edge (forward a) (forward b) (forward c) ↔ M.edge a b c)

namespace PartialAuto

variable {M} {D E H : M.ClosedCode}

/-- Any isomorphism of the two closed subtypes is represented by a
native partial automorphism; no assumption on points outside the
subtypes is imposed. -/
def ofSubtype
    (f : {x // D.val x = true} → {x // E.val x = true})
    (g : {x // E.val x = true} → {x // D.val x = true})
    (hl : ∀ x, g (f x) = x) (hr : ∀ x, f (g x) = x)
    (he : ∀ a b c, M.edge (f a).val (f b).val (f c).val ↔ M.edge a.val b.val c.val) :
    M.PartialAuto D E where
  toPartialMap := Matching.PartialMap.ofSubtype f g hl hr
  edge_iff := by
    intro a b c ha hb hc
    simpa only [Matching.PartialMap.ofSubtype_on f g hl hr _ ha,
      Matching.PartialMap.ofSubtype_on f g hl hr _ hb,
      Matching.PartialMap.ofSubtype_on f g hl hr _ hc] using he ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩

def symm (p : M.PartialAuto D E) : M.PartialAuto E D where
  toPartialMap := p.toPartialMap.symm
  edge_iff := by
    intro a b c ha hb hc
    have h := p.edge_iff (p.backward a) (p.backward b) (p.backward c)
      (p.mapsBack a ha) (p.mapsBack b hb) (p.mapsBack c hc)
    rw [p.rightInv a ha, p.rightInv b hb, p.rightInv c hc] at h
    exact h.symm

def comp (q : M.PartialAuto E H) (p : M.PartialAuto D E) : M.PartialAuto D H where
  toPartialMap := q.toPartialMap.comp p.toPartialMap
  edge_iff := by
    intro a b c ha hb hc
    exact (q.edge_iff _ _ _ (p.maps a ha) (p.maps b hb) (p.maps c hc)).trans
      (p.edge_iff a b c ha hb hc)

/-- Transport the trace of a closed set on D to E. -/
def transport (p : M.PartialAuto D E) (F : M.ClosedCode) : M.ClosedCode :=
  ⟨fun y => E.val y && F.val (p.backward y), by
    intro a b c he ha hb
    obtain ⟨haE, haF⟩ := (Bool.and_eq_true ..).mp ha
    obtain ⟨hbE, hbF⟩ := (Bool.and_eq_true ..).mp hb
    have hcE := E.property he haE hbE
    have hpre := (p.symm.edge_iff a b c haE hbE hcE).2 he
    exact (Bool.and_eq_true ..).mpr ⟨hcE, F.property hpre haF hbF⟩⟩

theorem transport_subset (p : M.PartialAuto D E) (F : M.ClosedCode) :
    M.closedContains (p.transport F) E = true :=
  (M.closedContains_iff _ _).2 (fun _ h => ((Bool.and_eq_true ..).mp h).1)

theorem transport_at (p : M.PartialAuto D E) (F : M.ClosedCode)
    (x : α) (hx : D.val x = true) :
    (p.transport F).val (p.forward x) = F.val x := by
  change (E.val (p.forward x) && F.val (p.backward (p.forward x))) = _
  rw [p.maps x hx, p.leftInv x hx]
  rfl

theorem transport_trace (p : M.PartialAuto D E) (F : M.ClosedCode) :
    p.transport (M.closedTrace F D) = p.transport F := by
  apply Subtype.ext
  funext y
  change (E.val y && (F.val (p.backward y) && D.val (p.backward y))) =
    (E.val y && F.val (p.backward y))
  cases h : E.val y with
  | false => simp
  | true => rw [p.mapsBack y h]; simp

theorem transport_inverse (p : M.PartialAuto D E) (F : M.ClosedCode)
    (hF : M.closedContains F D = true) : p.symm.transport (p.transport F) = F := by
  apply Subtype.ext
  funext x
  change (D.val x && (p.transport F).val (p.forward x)) = F.val x
  cases hd : D.val x with
  | true => rw [p.transport_at F x hd]; rfl
  | false =>
    have hf : F.val x = false := by
      cases h : F.val x with
      | false => rfl
      | true => have := (M.closedContains_iff F D).1 hF x h; simp_all
    simp [hf]

theorem transport_comp (p : M.PartialAuto D E) (q : M.PartialAuto E H)
    (F : M.ClosedCode) : (q.comp p).transport F = q.transport (p.transport F) := by
  apply Subtype.ext
  funext y
  change (H.val y && F.val (p.backward (q.backward y))) =
    (H.val y && (E.val (q.backward y) && F.val (p.backward (q.backward y))))
  cases hy : H.val y with
  | false => rfl
  | true => rw [q.mapsBack y hy]; rfl

/-- Transport preserves containment on the two closed domains. -/
theorem transport_contains (p : M.PartialAuto D E) (F G : M.ClosedCode)
    (hF : M.closedContains F D = true) :
    M.closedContains (p.transport F) (p.transport G) = true ↔
      M.closedContains F G = true := by
  rw [M.closedContains_iff, M.closedContains_iff]
  constructor
  · intro h x hx
    have hd := (M.closedContains_iff F D).1 hF x hx
    have h' := h (p.forward x) (by rwa [p.transport_at F x hd])
    rwa [p.transport_at G x hd] at h'
  · intro h y hy
    obtain ⟨hyE, hyF⟩ := (Bool.and_eq_true ..).mp hy
    exact (Bool.and_eq_true ..).mpr ⟨hyE, h _ hyF⟩

/-- Restrict the given bijection to a closed subset of its domain. -/
def restrict (p : M.PartialAuto D E) (F : M.ClosedCode)
    (hF : M.closedContains F D = true) : Matching.PartialMap F.val (p.transport F).val where
  forward := p.forward
  backward := p.backward
  maps := by
    intro x hx
    rwa [p.transport_at F x ((M.closedContains_iff F D).1 hF x hx)]
  mapsBack := fun _ h => ((Bool.and_eq_true ..).mp h).2
  leftInv := fun x hx => p.leftInv x ((M.closedContains_iff F D).1 hF x hx)
  rightInv := fun y hy => p.rightInv y ((Bool.and_eq_true ..).mp hy).1

theorem transport_rank (p : M.PartialAuto D E) (F : M.ClosedCode)
    (hF : M.closedContains F D = true) (ground : List α) (hn : ground.Nodup)
    (hAll : ∀ x, x ∈ ground) :
    M.closedRank ground (p.transport F) = M.closedRank ground F := by
  have he := Matching.outside_length ground hn hAll (p.restrict F hF)
  have h₁ := List.length_eq_countP_add_countP F.val (l := ground)
  have h₂ := List.length_eq_countP_add_countP (p.transport F).val (l := ground)
  change (ground.filter (fun x => !F.val x)).length =
    (ground.filter (fun x => !(p.transport F).val x)).length at he
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter] at he
  have hc (A : α → Bool) : ground.countP (fun a => decide ¬ A a = true) =
      ground.countP (fun a => !A a) := by
    apply List.countP_congr
    intro x _
    cases A x <;> decide
  rw [hc] at h₁ h₂
  unfold closedRank
  omega

/-- Two totalisations of the same partial automorphism have the same
inverse on the range, and hence induce the same trace transport. -/
theorem backward_congr (p q : M.PartialAuto D E)
    (h : ∀ x, D.val x = true → p.forward x = q.forward x) (y : α) (hy : E.val y = true) :
    p.backward y = q.backward y := by
  have he := h (p.backward y) (p.mapsBack y hy)
  rw [p.rightInv y hy] at he
  exact (q.leftInv _ (p.mapsBack y hy)).symm.trans (congrArg q.backward he).symm

theorem transport_congr (p q : M.PartialAuto D E)
    (h : ∀ x, D.val x = true → p.forward x = q.forward x) (F : M.ClosedCode) :
    p.transport F = q.transport F := by
  apply Subtype.ext
  funext y
  change (E.val y && F.val (p.backward y)) = (E.val y && F.val (q.backward y))
  cases hy : E.val y
  · rfl
  · rw [p.backward_congr q h y hy]


/-- The upper counts on the E trace lattice agree after transport. -/
theorem transported_upper_counts (p : M.PartialAuto D E)
    (ground : List α) (hn : ground.Nodup) (hAll : ∀ x, x ∈ ground)
    (L : List M.ClosedCode)
    (hbal : ∀ d e, M.closedRank ground d = M.closedRank ground e →
      Balance.countAbove M.closedContains L d = Balance.countAbove M.closedContains L e)
    (G : M.ClosedCode) :
    Balance.countAbove M.closedContains (L.map p.transport) G =
      Balance.countAbove M.closedContains (L.map (fun C => M.closedTrace C E)) G := by
  by_cases hG : M.closedContains G E = true
  · let F := p.symm.transport G
    have hF : M.closedContains F D = true := p.symm.transport_subset G
    have he : p.transport F = G := p.symm.transport_inverse G hG
    rw [M.trace_upper_counts L G E hG, ← hbal F G (by rw [← he]; exact (p.transport_rank F hF ground hn hAll).symm)]
    unfold Balance.countAbove
    rw [List.countP_map]
    apply List.countP_congr
    intro C _
    change M.closedContains G (p.transport C) = true ↔ _
    rw [← he, p.transport_contains F C hF]
  · unfold Balance.countAbove
    have hzero (K : List M.ClosedCode) (hK : ∀ C ∈ K, M.closedContains C E = true) :
        K.countP (M.closedContains G) = 0 := by
      apply List.countP_eq_zero.mpr
      intro C hc hg
      exact hG ((M.closedContains_iff G E).2
        (fun x hx => (M.closedContains_iff C E).1 (hK C hc) x
          ((M.closedContains_iff G C).1 hg x hx)))
    rw [hzero _ (by
      intro C hc
      obtain ⟨K, _, rfl⟩ := List.mem_map.mp hc
      exact p.transport_subset K), hzero _ (by
      intro C hc
      obtain ⟨K, _, rfl⟩ := List.mem_map.mp hc
      exact (M.closedContains_iff _ _).2 (fun _ h => ((Bool.and_eq_true ..).mp h).2))]

/-- Every exact trace class has the same size as its transported class. -/
theorem trace_class_count (p : M.PartialAuto D E)
    (ground : List α) (hn : ground.Nodup) (hAll : ∀ x, x ∈ ground)
    (L : List M.ClosedCode)
    (hbal : ∀ d e, M.closedRank ground d = M.closedRank ground e →
      Balance.countAbove M.closedContains L d = Balance.countAbove M.closedContains L e)
    (F : M.ClosedCode) (hF : M.closedContains F D = true) :
    M.exactTraceCount (L.map (fun C => M.closedTrace C D)) F =
      M.exactTraceCount (L.map (fun C => M.closedTrace C E)) (p.transport F) := by
  have he := M.trace_exact_counts ground hAll _ _
    (p.transported_upper_counts ground hn hAll L hbal) (p.transport F)
  rw [← he]
  classical
  unfold exactTraceCount
  rw [List.countP_map, List.countP_map]
  apply List.countP_congr
  intro C _
  simp only [Function.comp_apply, decide_eq_true_eq]
  constructor
  · intro h
    rw [← h, p.transport_trace]
  · intro h
    have hCD : M.closedContains (M.closedTrace C D) D = true :=
      (M.closedContains_iff _ _).2 (fun _ h => ((Bool.and_eq_true ..).mp h).2)
    have h' := congrArg p.symm.transport ((p.transport_trace C).trans h)
    simpa only [p.transport_inverse _ hCD, p.transport_inverse F hF] using h'


end PartialAuto
end SteinerEPPA.System
