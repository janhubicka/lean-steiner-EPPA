import SteinerEPPA.Relabel
import SteinerEPPA.Basic

namespace SteinerEPPA.Parity

variable {α : Type u} {κ : Type v} (member : α → κ → Bool)

/-- The actual vertices (i,χ), with the valuation represented by its
zero-extension outside the incident candidates. -/
structure Vertex where
  point : α
  val : κ → Bool
  off : ∀ T, member point T = false → val T = false

namespace Vertex

variable {member}

theorem ext {a b : Vertex member} (hp : a.point = b.point) (hv : a.val = b.val) : a = b := by
  cases a; cases b; cases hp; cases hv; rfl

end Vertex

def vertexAt (v : Rows member) (i : α) : Vertex member := ⟨i, (v i).val, (v i).property⟩

def baseVertex (i : α) : Vertex member := vertexAt member (zeroValuation member) i

theorem baseVertex_injective : Function.Injective (baseVertex member) := by
  intro a b h
  exact congrArg Vertex.point h

noncomputable def flipVertex (E : κ → Bool) (P : α → Bool) (a : Vertex member) : Vertex member :=
  ⟨a.point, fun T => a.val T ^^ flipBit member E P T a.point,
    fun T h => by
      change (a.val T ^^ flipBit member E P T a.point) = false
      rw [a.off T h, flipBit_nonmember member E P T a.point h]
      rfl⟩

theorem flipVertex_fixed (E : κ → Bool) (P : α → Bool) (a : Vertex member) (ha : P a.point = true) :
    flipVertex member E P a = a := by
  apply Vertex.ext
  · rfl
  funext T
  change (a.val T ^^ flipBit member E P T a.point) = a.val T
  rw [flipBit_fixed member E P T a.point ha, Bool.xor_false]

theorem flipVertex_involutive (E : κ → Bool) (P : α → Bool) (a : Vertex member) :
    flipVertex member E P (flipVertex member E P a) = a := by
  apply Vertex.ext
  · rfl
  funext T
  change (a.val T ^^ flipBit member E P T a.point ^^ flipBit member E P T a.point) = a.val T
  rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

noncomputable def flipPerm (E : κ → Bool) (P : α → Bool) : Permutation (Vertex member) :=
  ⟨flipVertex member E P, flipVertex member E P,
    flipVertex_involutive member E P, flipVertex_involutive member E P⟩

def relabelVertex (s : Relabel member) (a : Vertex member) : Vertex member :=
  ⟨s.point.forward a.point, fun T => a.val (s.candidate.backward T),
    fun T h => a.off _ (by
      have H := s.incidence a.point (s.candidate.backward T)
      rw [s.candidate.rightInv] at H
      exact H.symm.trans h)⟩

theorem relabelVertex_symm (s : Relabel member) (a : Vertex member) :
    relabelVertex member s.symm (relabelVertex member s a) = a := by
  apply Vertex.ext (s.point.leftInv a.point)
  funext T
  change a.val (s.candidate.backward (s.candidate.forward T)) = a.val T
  rw [s.candidate.leftInv]

def relabelPerm (s : Relabel member) : Permutation (Vertex member) :=
  ⟨relabelVertex member s, relabelVertex member s.symm, relabelVertex_symm member s,
    fun a => relabelVertex_symm member s.symm a⟩

theorem relabelVertex_comp (q p : Relabel member) (a : Vertex member) :
    relabelVertex member (q.comp p) a = relabelVertex member q (relabelVertex member p a) := rfl

theorem relabelVertex_base (s : Relabel member) (i : α) :
    relabelVertex member s (baseVertex member i) = baseVertex member (s.point.forward i) := rfl

/-- Lift a candidate by choosing exactly one valuation vertex over each of
its ground points. No restriction is needed on unused rows. -/
def Lift (T : κ) (v : Rows member) : Subset (Vertex member) :=
  fun a => ∃ i, member i T = true ∧ a = vertexAt member v i

def EdgeFamily (ground : List α) (E : κ → Bool) (X : Subset (Vertex member)) : Prop :=
  ∃ (T : κ) (v : Rows member), X = Lift member T v ∧ edgeParity member ground E T v = true

def image {β : Type w} (f : α → β) (X : Subset α) : Subset β := fun b => ∃ a, X a ∧ f a = b

theorem image_comp {β : Type w} {γ : Type z} (f : α → β) (g : β → γ) (X : Subset α) :
    image (g ∘ f) X = image g (image f X) := by
  funext c; apply propext
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨f a, ⟨a, ha, rfl⟩, rfl⟩
  · rintro ⟨b, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨a, ha, rfl⟩

theorem image_inverse (p : Permutation α) (X : Subset α) :
    image p.backward (image p.forward X) = X := by
  funext a; apply propext
  constructor
  · rintro ⟨b, ⟨x, hx, rfl⟩, he⟩
    rw [p.leftInv] at he
    exact he ▸ hx
  · intro ha
    exact ⟨p.forward a, ⟨a, ha, rfl⟩, p.leftInv a⟩

theorem image_lift_flip (E : κ → Bool) (P : α → Bool) (T : κ) (v : Rows member) :
    image (flipVertex member E P) (Lift member T v) =
      Lift member T (fun i => flipValuation member E P i (v i)) := by
  funext a; apply propext
  constructor
  · rintro ⟨b, ⟨i, hi, rfl⟩, rfl⟩
    exact ⟨i, hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨vertexAt member v i, ⟨i, hi, rfl⟩, rfl⟩

theorem image_lift_relabel (s : Relabel member) (T : κ) (v : Rows member) :
    image (relabelVertex member s) (Lift member T v) =
      Lift member (s.candidate.forward T) (relabelRows member s v) := by
  have hrow (i : α) : relabelVertex member s (vertexAt member v i) =
      vertexAt member (relabelRows member s v) (s.point.forward i) := by
    apply Vertex.ext
    · rfl
    funext U
    change (v i).val (s.candidate.backward U) = (v (s.point.backward (s.point.forward i))).val (s.candidate.backward U)
    exact (congrArg (fun j => (v j).val (s.candidate.backward U)) (s.point.leftInv i)).symm
  funext a; apply propext
  constructor
  · rintro ⟨b, ⟨i, hi, rfl⟩, rfl⟩
    exact ⟨s.point.forward i, (s.incidence i T).trans hi, hrow i⟩
  · rintro ⟨i, hi, rfl⟩
    let j := s.point.backward i
    have hj : member j T = true := by
      rw [← s.incidence j T]
      change member (s.point.forward (s.point.backward i)) (s.candidate.forward T) = true
      rwa [s.point.rightInv]
    refine ⟨vertexAt member v j, ⟨j, hj, rfl⟩, ?_⟩
    rw [hrow, show s.point.forward j = i from s.point.rightInv i]

/-- The actual lifted family is carried to the restricted-indicator family
by the flip, in both directions. -/
theorem edgeFamily_flip_iff (ground : List α) (hn : ground.Nodup) (hAll : ∀ i, i ∈ ground)
    (E : κ → Bool) (P : α → Bool) (X : Subset (Vertex member)) :
    EdgeFamily member ground (restricted member E P) (image (flipVertex member E P) X) ↔
    EdgeFamily member ground E X := by
  constructor
  · rintro ⟨T, v, hv, hp⟩
    have he := edgeParity_flip member ground hn hAll E P T (fun i => flipValuation member E P i (v i))
    have hr : (fun i => flipValuation member E P i (flipValuation member E P i (v i))) = v :=
      funext (fun i => flipValuation_involutive member E P i (v i))
    rw [hr] at he
    refine ⟨T, (fun i => flipValuation member E P i (v i)), ?_, he.symm.trans hp⟩
    have H := congrArg (image (flipVertex member E P)) hv
    change image (flipPerm member E P).backward (image (flipPerm member E P).forward X) = _ at H
    rw [image_inverse, image_lift_flip] at H
    exact H
  · rintro ⟨T, v, rfl, hp⟩
    exact ⟨T, (fun i => flipValuation member E P i (v i)), image_lift_flip member E P T v,
      (edgeParity_flip member ground hn hAll E P T v).trans hp⟩

/-- The actual lifted family is carried along a relabelling. -/
theorem edgeFamily_relabel_forward (ground : List α) (hn : ground.Nodup) (hAll : ∀ i, i ∈ ground)
    (s : Relabel member) (E F : κ → Bool) (hE : ∀ T, F (s.candidate.forward T) = E T)
    (X : Subset (Vertex member)) (h : EdgeFamily member ground E X) :
    EdgeFamily member ground F (image (relabelVertex member s) X) := by
  obtain ⟨T, v, rfl, hp⟩ := h
  exact ⟨s.candidate.forward T, relabelRows member s v, image_lift_relabel member s T v,
    (edgeParity_relabel member ground hn hAll s E F hE T v).trans hp⟩

theorem edgeFamily_relabel_iff (ground : List α) (hn : ground.Nodup) (hAll : ∀ i, i ∈ ground)
    (s : Relabel member) (E F : κ → Bool) (hE : ∀ T, F (s.candidate.forward T) = E T)
    (X : Subset (Vertex member)) : EdgeFamily member ground F (image (relabelVertex member s) X) ↔
    EdgeFamily member ground E X := by
  constructor
  · intro h
    have hE' (T : κ) : E (s.symm.candidate.forward T) = F T := by
      change E (s.candidate.backward T) = F T
      rw [← hE, s.candidate.rightInv]
    have H := edgeFamily_relabel_forward member ground hn hAll s.symm F E hE' _ h
    change EdgeFamily member ground E (image (relabelPerm member s).backward (image (relabelPerm member s).forward X)) at H
    rwa [image_inverse] at H
  · exact edgeFamily_relabel_forward member ground hn hAll s E F hE X

/-- The permutation chosen for one partial automorphism. -/
noncomputable def extension (E : κ → Bool) (P Q : α → Bool) (s : Relabel member) : Permutation (Vertex member) :=
    (flipPerm member E Q).comp ((relabelPerm member s).comp (flipPerm member E P))

/-- For partial-isomorphism data, τ_Q σ τ_P preserves and reflects B. -/
theorem extension_edgeFamily (ground : List α) (hn : ground.Nodup) (hAll : ∀ i, i ∈ ground)
    (E : κ → Bool) (P Q : α → Bool) (s : Relabel member)
    (hPQ : ∀ i, Q (s.point.forward i) = P i)
    (hE : ∀ T, (∀ i, member i T = true → P i = true) → E (s.candidate.forward T) = E T)
    (X : Subset (Vertex member)) :
    EdgeFamily member ground E (image (extension member E P Q s).forward X) ↔ EdgeFamily member ground E X := by
  have hs := restricted_relabel member s E P Q hPQ hE
  have he := edgeFamily_relabel_iff member ground hn hAll s (restricted member E P) (restricted member E Q) hs
    (image (flipVertex member E P) X)
  have hp := edgeFamily_flip_iff member ground hn hAll E P X
  change EdgeFamily member ground E (image ((flipVertex member E Q) ∘ ((relabelVertex member s) ∘ flipVertex member E P)) X) ↔ _
  rw [image_comp, image_comp]
  -- Apply the Q-flip in the opposite direction using its involution.
  have H' := edgeFamily_flip_iff member ground hn hAll E Q
    (image (flipVertex member E Q) (image (relabelVertex member s) (image (flipVertex member E P) X)))
  change EdgeFamily member ground (restricted member E Q) (image (flipPerm member E Q).backward (image (flipPerm member E Q).forward _)) ↔ _ at H'
  rw [image_inverse] at H'
  exact H'.symm.trans (he.trans hp)

/-- The extension sends the embedded vertex i to the required embedded vertex. -/
theorem extension_extends (E : κ → Bool) (P Q : α → Bool) (s : Relabel member)
    (hPQ : ∀ i, Q (s.point.forward i) = P i) (i : α) (hi : P i = true) :
    (extension member E P Q s).forward (baseVertex member i) = baseVertex member (s.point.forward i) := by
  change flipVertex member E Q (relabelVertex member s (flipVertex member E P (baseVertex member i))) = _
  rw [flipVertex_fixed member E P _ hi, relabelVertex_base,
    flipVertex_fixed member E Q _ (by change Q (s.point.forward i) = true; rw [hPQ, hi])]

/-- The formula defines coherent extensions whenever the chosen relabellings
compose. -/
theorem extension_coherent (E : κ → Bool) (P Q R : α → Bool) (p q : Relabel member) (a : Vertex member) :
    (extension member E P R (q.comp p)).forward a =
      (extension member E Q R q).forward ((extension member E P Q p).forward a) := by
  change flipVertex member E R (relabelVertex member (q.comp p) (flipVertex member E P a)) =
    flipVertex member E R (relabelVertex member q (flipVertex member E Q (flipVertex member E Q
      (relabelVertex member p (flipVertex member E P a)))))
  rw [flipVertex_involutive, relabelVertex_comp]

end SteinerEPPA.Parity
