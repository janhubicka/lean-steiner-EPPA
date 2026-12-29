import SteinerEPPA.TraceTransport

namespace SteinerEPPA.System

variable {α : Type u} (M : System α)

/-- Fixed numbering of every trace class by the list positions. -/
noncomputable def traceClass (L : List M.ClosedCode) (D F : M.ClosedCode) : List (Fin L.length) := by
  classical
  exact (List.finRange L.length).filter (fun i => decide (M.closedTrace (L.get i) D = F))

theorem mem_traceClass (L : List M.ClosedCode) (D F : M.ClosedCode) (i : Fin L.length) :
    i ∈ M.traceClass L D F ↔ M.closedTrace (L.get i) D = F := by
  classical
  simp [traceClass]

theorem traceClass_nodup (L : List M.ClosedCode) (D F : M.ClosedCode) :
    (M.traceClass L D F).Nodup := by
  unfold traceClass
  exact List.Pairwise.filter _ (List.nodup_finRange _)

theorem index_map_get {β : Type v} (L : List β) :
    (List.finRange L.length).map L.get = L := by
  rw [List.finRange, List.map_ofFn]
  exact List.ofFn_getElem

theorem traceClass_length (L : List M.ClosedCode) (D F : M.ClosedCode) :
    (M.traceClass L D F).length = M.exactTraceCount (L.map (fun C => M.closedTrace C D)) F := by
  classical
  unfold traceClass exactTraceCount
  rw [← List.countP_eq_length_filter, List.countP_map]
  calc
    _ = ((List.finRange L.length).map L.get).countP
        (fun C => decide (M.closedTrace C D = F)) := by rw [List.countP_map]; rfl
    _ = _ := by rw [index_map_get]; rfl

theorem trace_subset (C D : M.ClosedCode) :
    M.closedContains (M.closedTrace C D) D = true :=
  (M.closedContains_iff _ _).2 (fun _ h => ((Bool.and_eq_true ..).mp h).2)

abbrev Balanced (ground : List α) (L : List M.ClosedCode) : Prop :=
  ∀ d e, M.closedRank ground d = M.closedRank ground e →
    Balance.countAbove M.closedContains L d = Balance.countAbove M.closedContains L e

/-- Matching is unchanged upon replacing the target list by an equal one. -/
theorem matchAt_target_congr {β : Type v} (A B C : List β) (h : B = C)
    (hAB : A.length = B.length) (hAC : A.length = C.length) (i : β) (hi : i ∈ A) :
    Matching.matchAt A B hAB i hi = Matching.matchAt A C hAC i hi := by
  subst C
  rfl

namespace PartialAuto

variable {M} {D E H : M.ClosedCode}
variable (ground : List α) (hn : ground.Nodup) (hAll : ∀ x, x ∈ ground)
variable (L : List M.ClosedCode) (hbal : M.Balanced ground L)

include ground hn hAll hbal in
theorem class_length (p : M.PartialAuto D E) (F : M.ClosedCode)
    (hF : M.closedContains F D = true) :
    (M.traceClass L D F).length = (M.traceClass L E (p.transport F)).length := by
  rw [M.traceClass_length, M.traceClass_length]
  exact p.trace_class_count ground hn hAll L hbal F hF

/-- Match numbers in each trace class, including the full-domain trace.
Restriction to the union of supports drops that last class. -/
noncomputable def traceMatch (p : M.PartialAuto D E) (i : Fin L.length) : Fin L.length :=
  let F := M.closedTrace (L.get i) D
  Matching.matchAt (M.traceClass L D F) (M.traceClass L E (p.transport F))
    (p.class_length ground hn hAll L hbal F (M.trace_subset (L.get i) D))
    i ((M.mem_traceClass L D F i).2 rfl)

theorem traceMatch_mem (p : M.PartialAuto D E) (i : Fin L.length) :
    M.closedTrace (L.get (p.traceMatch ground hn hAll L hbal i)) E =
      p.transport (M.closedTrace (L.get i) D) := by
  apply (M.mem_traceClass L E _ _).1
  exact Matching.matchAt_mem _ _ _ _ _

theorem traceMatch_at (p : M.PartialAuto D E) (i : Fin L.length) (F : M.ClosedCode)
    (hi : M.closedTrace (L.get i) D = F) :
    p.traceMatch ground hn hAll L hbal i =
      Matching.matchAt (M.traceClass L D F) (M.traceClass L E (p.transport F))
        (p.class_length ground hn hAll L hbal F (hi ▸ M.trace_subset (L.get i) D))
        i ((M.mem_traceClass L D F i).2 hi) := by
  subst F
  rfl

theorem traceMatch_comp (p : M.PartialAuto D E) (q : M.PartialAuto E H)
    (i : Fin L.length) :
    (q.comp p).traceMatch ground hn hAll L hbal i =
      q.traceMatch ground hn hAll L hbal (p.traceMatch ground hn hAll L hbal i) := by
  let F := M.closedTrace (L.get i) D
  have hF := M.trace_subset (L.get i) D
  let j := p.traceMatch ground hn hAll L hbal i
  have hj : M.closedTrace (L.get j) E = p.transport F :=
    p.traceMatch_mem ground hn hAll L hbal i
  have hci : i ∈ M.traceClass L D F := (M.mem_traceClass L D F i).2 rfl
  have hj' := p.traceMatch_at ground hn hAll L hbal i F rfl
  have hc := (q.comp p).class_length ground hn hAll L hbal F hF
  rw [p.transport_comp q F] at hc
  change (q.comp p).traceMatch ground hn hAll L hbal i =
    q.traceMatch ground hn hAll L hbal j
  calc
    _ = Matching.matchAt (M.traceClass L D F) (M.traceClass L H (q.transport (p.transport F))) hc i hci := by
      rw [(q.comp p).traceMatch_at ground hn hAll L hbal i F rfl]
      apply matchAt_target_congr
      exact congrArg (M.traceClass L H) (p.transport_comp q F)
    _ = Matching.matchAt (M.traceClass L E (p.transport F))
        (M.traceClass L H (q.transport (p.transport F))) (q.class_length ground hn hAll L hbal _ (p.transport_subset F))
        (Matching.matchAt (M.traceClass L D F) (M.traceClass L E (p.transport F))
          (p.class_length ground hn hAll L hbal F hF) i hci) (Matching.matchAt_mem _ _ _ _ _) :=
      (Matching.matchAt_comp _ _ _ (M.traceClass_nodup L E _) _ _ _ _).symm
    _ = _ := by
      have h := q.traceMatch_at ground hn hAll L hbal j _ hj
      rw [h]
      congr

theorem traceMatch_inverse (p : M.PartialAuto D E) (i : Fin L.length) :
    p.symm.traceMatch ground hn hAll L hbal (p.traceMatch ground hn hAll L hbal i) = i := by
  let F := M.closedTrace (L.get i) D
  have hF := M.trace_subset (L.get i) D
  let j := p.traceMatch ground hn hAll L hbal i
  have hj : M.closedTrace (L.get j) E = p.transport F :=
    p.traceMatch_mem ground hn hAll L hbal i
  have H := p.symm.traceMatch_at ground hn hAll L hbal j _ hj
  have he := p.transport_inverse F hF
  have hlen := p.class_length ground hn hAll L hbal F hF
  change p.symm.traceMatch ground hn hAll L hbal j = i
  calc
    _ = Matching.matchAt (M.traceClass L E (p.transport F)) (M.traceClass L D F) hlen.symm j
        ((M.mem_traceClass L E _ _).2 hj) := by
      rw [H]
      apply matchAt_target_congr
      exact congrArg (M.traceClass L D) he
    _ = i := by
      exact Matching.matchAt_inverse _ _ (M.traceClass_nodup L E _) _ _ _

theorem traceMatch_congr (p q : M.PartialAuto D E)
    (h : ∀ x, D.val x = true → p.forward x = q.forward x) (i : Fin L.length) :
    p.traceMatch ground hn hAll L hbal i = q.traceMatch ground hn hAll L hbal i := by
  let F := M.closedTrace (L.get i) D
  rw [p.traceMatch_at ground hn hAll L hbal i F rfl,
    q.traceMatch_at ground hn hAll L hbal i F rfl]
  apply matchAt_target_congr
  exact congrArg (M.traceClass L E) (p.transport_congr q h F)


end PartialAuto
end SteinerEPPA.System
