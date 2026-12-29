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
  have hp := Permutation.ext p.toPermutation q.toPermutation h
  cases p
  cases q
  cases hp
  rfl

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

/-- Transport a coherent witness along an induced embedding equipped
with a multiplicative automorphism extension. The proof is shared by
the ordinary and the order-sensitive completion theorems. -/
theorem witness_transport {β γ : Type} (N : System β) (P : System γ)
    (e : α → β) (j : β → γ)
    (ext : ∀ D E : M.ClosedCode, M.PartialAuto D E → Permutation β)
    (hM : M.Complete) (hW : M.IsCoherentWitness N e ext)
    (s : N.Automorphism → P.Automorphism)
    (hfinP : ∃ L : List γ, ∀ b, b ∈ L) (hj : Function.Injective j)
    (hjedge : ∀ x y z, P.edge (j x) (j y) (j z) ↔ N.edge x y z)
    (hson : ∀ g x, (s g).forward (j x) = j (g.forward x))
    (hscomp : ∀ g h, s (h.comp g) = (s h).comp (s g)) :
    ∃ ex : ∀ D E : M.ClosedCode, M.PartialAuto D E → Permutation γ,
      M.IsCoherentWitness P (j ∘ e) ex := by
  obtain ⟨_,hinj,hedge,_,hauto,hon,hcoh,hcongr⟩ := hW
  let g (D E : M.ClosedCode) (p : M.PartialAuto D E) : N.Automorphism :=
    ⟨ext D E p, hauto D E p⟩
  let ex (D E : M.ClosedCode) (p : M.PartialAuto D E) : Permutation γ :=
    (s (g D E p)).toPermutation
  have hE (x y z : α) : P.edge (j (e x)) (j (e y)) (j (e z)) ↔ M.edge x y z :=
    (hjedge (e x) (e y) (e z)).trans (hedge x y z)
  have he : Function.Injective (j ∘ e) := fun _ _ h => hinj (hj h)
  refine ⟨ex, hfinP, he, hE, M.complete_image_closed P (j ∘ e) hM hE, ?_, ?_, ?_, ?_⟩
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

/-- The entire deduction of complete coherent EPPA from the main theorem
and Cameron's equivariant completion interface. The existence of such
completions is the external mathematical input. -/
theorem complete_coherent_eppa_of_completion (ground : List α) (hAll : ∀ x, x ∈ ground)
    (hM : M.Complete)
    (hCam : ∀ (β : Type) (N : System β), (∃ L : List β, ∀ b, b ∈ L) → N.HasEquivariantCompletion) :
    M.CompleteCoherentEPPA := by
  obtain ⟨β,N,e,ext,hW⟩ := M.coherent_eppa ground hAll
  obtain ⟨γ,P,j,s,hfinP,hcP,hj,hjedge,hson,hscomp⟩ := hCam β N hW.1
  obtain ⟨ex,hW'⟩ := M.witness_transport N P e j ext hM hW s hfinP hj hjedge hson hscomp
  exact ⟨γ,P,j ∘ e,ex,hcP,hW'⟩

end SteinerEPPA.System
