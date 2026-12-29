import SteinerEPPA.SteinerWitness

namespace SteinerEPPA.System

variable {α : Type u} (M : System α)

def Complete : Prop := ∀ a b, a ≠ b → ∃ c, M.edge a b c

/-- An automorphism is a permutation preserving and reflecting triples. -/
structure Automorphism extends Permutation α where
  edge_iff : ∀ x y z, M.edge (forward x) (forward y) (forward z) ↔ M.edge x y z

namespace Automorphism
variable {M}

def comp (q p : M.Automorphism) : M.Automorphism where
  toPermutation := q.toPermutation.comp p.toPermutation
  edge_iff := fun x y z => (q.edge_iff _ _ _).trans (p.edge_iff x y z)

theorem ext (p q : M.Automorphism) (h : ∀ x, p.forward x = q.forward x) : p = q := by
  have hf := funext h
  have hb : p.backward = q.backward := by
    funext x
    have H := h (p.backward x)
    rw [p.rightInv] at H
    exact (q.leftInv (p.backward x)).symm.trans (congrArg q.backward H).symm
  cases p with
  | mk p hp =>
    cases q with
    | mk q hq =>
      cases p; cases q; cases hf; cases hb; rfl

end Automorphism

/-- The precise external completion interface needed in Section 4: a
finite complete induced extension and a homomorphism on automorphisms
extending the given action. This is a hypothesis, not a Lean axiom. -/
def HasEquivariantCompletion : Prop :=
  ∃ (β : Type) (N : System β) (e : α → β)
      (s : M.Automorphism → N.Automorphism),
    (∃ L : List β, ∀ b, b ∈ L) ∧ N.Complete ∧ Function.Injective e ∧
    (∀ x y z, N.edge (e x) (e y) (e z) ↔ M.edge x y z) ∧
    (∀ g x, (s g).forward (e x) = e (g.forward x)) ∧
    (∀ g h, s (h.comp g) = (s h).comp (s g))

def CompleteCoherentEPPA : Prop :=
  ∃ (β : Type) (N : System β) (e : α → β)
      (extend : ∀ D E : M.ClosedCode, M.PartialAuto D E → Permutation β),
    N.Complete ∧ M.IsCoherentWitness N e extend

/-- A complete induced subsystem is closed in every partial Steiner system
containing it. -/
theorem complete_image_closed {β : Type v} (N : System β) (e : α → β)
    (hM : M.Complete)
    (hE : ∀ x y z, N.edge (e x) (e y) (e z) ↔ M.edge x y z) :
    N.Closed (fun b => ∃ a, b = e a) := by
  intro a b c h ha hb
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, rfl⟩ := hb
  have hxy : x ≠ y := fun heq => (N.distinct h).1 (congrArg e heq)
  obtain ⟨z, hz⟩ := hM x y hxy
  exact ⟨z, N.unique h ((hE x y z).2 hz)⟩

/-- The entire deduction of complete coherent EPPA from the main theorem
and Cameron's equivariant completion interface. The existence of such
completions is the external mathematical input. -/
theorem complete_coherent_eppa_of_completion (ground : List α) (hAll : ∀ x, x ∈ ground)
    (hM : M.Complete)
    (hCam : ∀ (β : Type) (N : System β), (∃ L : List β, ∀ b, b ∈ L) → N.HasEquivariantCompletion) :
    M.CompleteCoherentEPPA := by
  obtain ⟨β, N, e, ext, hfin, hinj, hedge, _, hauto, hon, hcoh, hcongr⟩ := M.coherent_eppa ground hAll
  obtain ⟨γ, P, j, s, hfinP, hcP, hj, hjedge, hson, hscomp⟩ := hCam β N hfin
  let g (D E : M.ClosedCode) (p : M.PartialAuto D E) : N.Automorphism :=
    ⟨ext D E p, hauto D E p⟩
  let ex (D E : M.ClosedCode) (p : M.PartialAuto D E) : Permutation γ :=
    (s (g D E p)).toPermutation
  have hE (x y z : α) : P.edge (j (e x)) (j (e y)) (j (e z)) ↔ M.edge x y z :=
    (hjedge (e x) (e y) (e z)).trans (hedge x y z)
  have he : Function.Injective (j ∘ e) := fun _ _ h => hinj (hj h)
  refine ⟨γ, P, j ∘ e, ex, hcP, hfinP, he, hE, M.complete_image_closed P (j ∘ e) hM hE, ?_, ?_, ?_, ?_⟩
  · intro D E p x y z
    exact (s (g D E p)).edge_iff x y z
  · intro D E p x hx
    change (s (g D E p)).forward (j (e x)) = j (e (p.forward x))
    rw [hson, show (g D E p).forward (e x) = e (p.forward x) from hon D E p x hx]
  · intro D E H p q x
    have heq : g D H (q.comp p) = (g E H q).comp (g D E p) :=
      Automorphism.ext _ _ (hcoh D E H p q)
    change (s (g D H (q.comp p))).forward x = (s (g E H q)).forward ((s (g D E p)).forward x)
    rw [heq, hscomp]
    rfl
  · intro D E p q h b
    have heq : g D E p = g D E q := Automorphism.ext _ _ (hcongr D E p q h)
    change (s (g D E p)).forward b = (s (g D E q)).forward b
    rw [heq]

end SteinerEPPA.System
