import SteinerEPPA.ValuationCount

namespace SteinerEPPA.System

variable {α : Type} (M : System α)

/-- Exact order, expressed by a duplicate-free exhaustive enumeration. -/
def HasOrder (_M : System α) (w : Nat) : Prop :=
  ∃ L : List α, L.Nodup ∧ (∀ x, x ∈ L) ∧ L.length = w

def Admissible (w : Nat) : Prop := w % 6 = 1 ∨ w % 6 = 3

/-- The order-sensitive strengthening of Cameron's completion interface. -/
def HasEquivariantExtensionOfOrder (w : Nat) : Prop :=
  ∃ (β : Type) (N : System β) (e : α → β) (s : M.Automorphism → N.Automorphism),
    N.HasOrder w ∧ N.Complete ∧ Function.Injective e ∧
    (∀ x y z, N.edge (e x) (e y) (e z) ↔ M.edge x y z) ∧
    (∀ g x, (s g).forward (e x) = e (g.forward x)) ∧
    (∀ g h, s (h.comp g) = (s h).comp (s g))

/-- The external result used in the paper: Cameron (2005), Theorem 2,
together with the strengthening immediately following its statement.
This is a proposition to be supplied by the cited result, not an axiom. -/
def CameronLargeOrders : Prop :=
  ∀ (β : Type) (N : System β) (v w : Nat),
    N.Complete → N.HasOrder v → Admissible w → 6*v^2 < w →
      N.HasEquivariantExtensionOfOrder w

def CompleteCoherentEPPAOfOrder (w : Nat) : Prop :=
  ∃ (β : Type) (N : System β) (e : α → β)
      (extend : ∀ D E : M.ClosedCode, M.PartialAuto D E → Permutation β),
    N.HasOrder w ∧ N.Complete ∧ M.IsCoherentWitness N e extend

/-- Composition with an equivariant extension preserves the coherent
choice, including independence from totalisations. -/
theorem witness_of_equivariant_extension {β : Type} (N : System β) (e : α → β)
    (ext : ∀ D E : M.ClosedCode, M.PartialAuto D E → Permutation β)
    (hM : M.Complete) (hW : M.IsCoherentWitness N e ext)
    (w : Nat) (hCam : N.HasEquivariantExtensionOfOrder w) :
    M.CompleteCoherentEPPAOfOrder w := by
  obtain ⟨hfin,hinj,hedge,_,hauto,hon,hcoh,hcongr⟩ := hW
  obtain ⟨γ,P,j,s,hord,hcP,hj,hjedge,hson,hscomp⟩ := hCam
  let g (D E : M.ClosedCode) (p : M.PartialAuto D E) : N.Automorphism :=
    ⟨ext D E p,hauto D E p⟩
  let ex (D E : M.ClosedCode) (p : M.PartialAuto D E) : Permutation γ :=
    (s (g D E p)).toPermutation
  have hE (x y z : α) : P.edge (j (e x)) (j (e y)) (j (e z)) ↔ M.edge x y z :=
    (hjedge (e x) (e y) (e z)).trans (hedge x y z)
  have he : Function.Injective (j ∘ e) := fun _ _ h => hinj (hj h)
  have hord' := hord
  obtain ⟨L,_,hL,_⟩ := hord'
  have hfinP : ∃ L : List γ, ∀ b, b ∈ L := ⟨L,hL⟩
  refine ⟨γ,P,j ∘ e,ex,hord,hcP,hfinP,he,hE,M.complete_image_closed P (j ∘ e) hM hE,?_,?_,?_,?_⟩
  · intro D E p x y z
    exact (s (g D E p)).edge_iff x y z
  · intro D E p x hx
    change (s (g D E p)).forward (j (e x)) = j (e (p.forward x))
    rw [hson,show (g D E p).forward (e x) = e (p.forward x) from hon D E p x hx]
  · intro D E H p q x
    have heq : g D H (q.comp p) = (g E H q).comp (g D E p) :=
      Automorphism.ext _ _ (hcoh D E H p q)
    change (s (g D H (q.comp p))).forward x = (s (g E H q)).forward ((s (g D E p)).forward x)
    rw [heq,hscomp]
    rfl
  · intro D E p q h b
    have heq : g D E p = g D E q := Automorphism.ext _ _ (hcongr D E p q h)
    change (s (g D E p)).forward b = (s (g D E q)).forward b
    rw [heq]

/-- Section 5's all-admissible-orders consequence. The only external
hypothesis is the order-sensitive Cameron theorem, stated explicitly. -/
theorem canonical_all_large_orders (ground : List α) (hn : ground.Nodup)
    (hAll : ∀ x, x ∈ ground) (x₀ : α) (hM : M.Complete) (hn3 : 3 ≤ ground.length)
    (hCam : CameronLargeOrders) :
    let d := M.canonicalPrepared ground hn hAll x₀
    ∃ L : List (FamilyPoint d.B), L.Nodup ∧ (∀ X, X ∈ L) ∧
      ∀ w, Admissible w → 6*L.length^8 < w → M.CompleteCoherentEPPAOfOrder w := by
  classical
  let d := M.canonicalPrepared ground hn hAll x₀
  obtain ⟨L,P,hL,hAllL,hAllP,hbound⟩ := M.canonical_smaller_witness_cardinality ground hn hAll x₀ hM hn3
  let Q := FiniteSets.dedup P
  have hQ : ∀ x, x ∈ Q := fun x => (FiniteSets.mem_dedup P x).mpr (hAllP x)
  have hle : Q.length ≤ P.length := by
    exact (FiniteSets.dedup_nodup P).length_le_of_subset (fun x hx => (FiniteSets.mem_dedup P x).mp hx)
  have hlt : Q.length < L.length^4 := Nat.lt_of_le_of_lt hle hbound
  have horder : d.smallSystem.HasOrder Q.length :=
    ⟨Q,FiniteSets.dedup_nodup P,hQ,rfl⟩
  refine ⟨L,hL,hAllL,?_⟩
  intro w hw hbig
  have hp : Q.length^2 ≤ L.length^8 := by
    calc
      _ ≤ (L.length^4)^2 := Nat.pow_le_pow_left (Nat.le_of_lt hlt) 2
      _ = _ := by rw [← Nat.pow_mul]
  have hw' : 6*Q.length^2 < w := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 6 hp) hbig
  obtain ⟨hc,hW⟩ := d.smaller_witness hM
  exact M.witness_of_equivariant_extension d.smallSystem d.smallEmbed
    (fun _ _ p => (d.smallExtend p).toPermutation) hM hW w
    (hCam _ _ _ _ hc horder hw hw')

end SteinerEPPA.System

namespace SteinerEPPA.System
variable {α : Type} (M : System α)

/-- The integer version of the final asymptotic threshold, with the
external Cameron input left explicit. -/
theorem canonical_readable_large_orders (ground : List α) (hn : ground.Nodup)
    (hAll : ∀ x, x ∈ ground) (x₀ : α) (hM : M.Complete) (hn3 : 3 ≤ ground.length)
    (hCam : CameronLargeOrders) (w : Nat) (hw : Admissible w)
    (hbig : let h := (ground.length+1).log2
      6*(2^(2^(2^(h*(h+3)/2+1))))^8 < w) :
    M.CompleteCoherentEPPAOfOrder w := by
  classical
  obtain ⟨L,hnL,hL,horder⟩ := M.canonical_all_large_orders ground hn hAll x₀ hM hn3 hCam
  obtain ⟨P,hnP,hP,hbound⟩ := M.canonical_ordinary_complete_bound ground hn hAll x₀ hM
  have he : L.length = P.length :=
    ((List.perm_ext_iff_of_nodup hnL hnP).mpr (fun x => iff_of_true (hL x) (hP x))).length_eq
  apply horder w hw
  rw [he]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left hbound 8)) hbig

end SteinerEPPA.System
