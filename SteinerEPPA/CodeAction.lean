import SteinerEPPA.UnionTags

namespace SteinerEPPA.Parity

variable {α : Type u} {κ : Type v} (member : α → κ → Bool)

abbrev CodeVec := Cameron.Vec (CodeCoord member)

/-- Relabel the presence and incidence coordinates by the inverse relabelling. -/
def codeRelabel (s : Relabel member) (v : CodeVec member) : CodeVec member :=
  fun
  | none => v none
  | some (.inl i) => v (some (.inl (s.point.backward i)))
  | some (.inr ⟨i,⟨T,hT⟩⟩) =>
      v (some (.inr ⟨s.point.backward i,⟨s.candidate.backward T,
        (s.incidence_backward i T).trans hT⟩⟩))

/-- A flip adds the corresponding presence coordinate to each selected bit. -/
noncomputable def codeFlip (E : κ → Bool) (P : α → Bool)
    (v : CodeVec member) : CodeVec member :=
  fun
  | none => v none
  | some (.inl i) => v (some (.inl i))
  | some (.inr ⟨i,T⟩) =>
      v (some (.inr ⟨i,T⟩)) ^^ (v (some (.inl i)) && flipBit member E P T.val i)

theorem codeRelabel_add (s : Relabel member) (v w : CodeVec member) :
    codeRelabel member s (Cameron.add v w) =
      Cameron.add (codeRelabel member s v) (codeRelabel member s w) := by
  funext c
  rcases c with _ | (_ | ⟨i,T⟩) <;> rfl

theorem codeFlip_add (E : κ → Bool) (P : α → Bool) (v w : CodeVec member) :
    codeFlip member E P (Cameron.add v w) =
      Cameron.add (codeFlip member E P v) (codeFlip member E P w) := by
  funext c
  rcases c with _ | (_ | ⟨i,T⟩)
  · rfl
  · rfl
  · change ((v _ ^^ w _) ^^ ((v _ ^^ w _) && flipBit member E P T.val i)) =
      ((v _ ^^ (v _ && flipBit member E P T.val i)) ^^
       (w _ ^^ (w _ && flipBit member E P T.val i)))
    cases v (some (.inr ⟨i,T⟩)) <;> cases w (some (.inr ⟨i,T⟩)) <;>
      cases v (some (.inl i)) <;> cases w (some (.inl i)) <;>
      cases flipBit member E P T.val i <;> rfl

theorem codeFlip_involutive (E : κ → Bool) (P : α → Bool) (v : CodeVec member) :
    codeFlip member E P (codeFlip member E P v) = v := by
  funext c
  rcases c with _ | (_ | ⟨i,T⟩)
  · rfl
  · rfl
  · change (v (some (.inr ⟨i,T⟩)) ^^ (v (some (.inl i)) && flipBit member E P T.val i) ^^
      (v (some (.inl i)) && flipBit member E P T.val i)) = v (some (.inr ⟨i,T⟩))
    rw [Bool.xor_assoc,Bool.xor_self,Bool.xor_false]

theorem codeRelabel_comp (q p : Relabel member) (v : CodeVec member) :
    codeRelabel member (q.comp p) v = codeRelabel member q (codeRelabel member p v) := by
  funext c
  rcases c with _ | (_ | ⟨i,T⟩) <;> rfl

theorem bitCoord_congr₂ (i j : α) (T U : κ) (hi : member i T = true)
    (hj : member j U = true) (hij : i = j) (hTU : T = U) :
    (some (.inr ⟨i,⟨T,hi⟩⟩) : CodeCoord member) = some (.inr ⟨j,⟨U,hj⟩⟩) := by
  subst j
  subst U
  rfl

theorem codeRelabel_inverse (s : Relabel member) (v : CodeVec member) :
    codeRelabel member s.symm (codeRelabel member s v) = v := by
  funext c
  rcases c with _ | (i | ⟨i,⟨T,hT⟩⟩)
  · rfl
  · change v (some (.inl (s.point.backward (s.point.forward i)))) = v (some (.inl i))
    rw [s.point.leftInv]
  · change v (some (.inr ⟨s.point.backward (s.point.forward i),
      ⟨s.candidate.backward (s.candidate.forward T),_⟩⟩)) = v (some (.inr ⟨i,⟨T,hT⟩⟩))
    exact congrArg v (bitCoord_congr₂ member _ _ _ _ _ _ (s.point.leftInv i) (s.candidate.leftInv T))

/-- Relabelling the encoding agrees with relabelling valuation vertices. -/
theorem codeRelabel_encode (s : Relabel member) (S : Subset (Vertex member)) :
    codeRelabel member s (encode member S) =
      encode member (image (relabelVertex member s) S) := by
  funext c
  rcases c with _ | (i | ⟨i,⟨T,hT⟩⟩)
  · rfl
  · apply Bool.eq_iff_iff.mpr
    change encode member S (some (.inl (s.point.backward i))) = true ↔ _
    rw [encode_present,encode_present]
    constructor
    · rintro ⟨a,ha,he⟩
      exact ⟨relabelVertex member s a, ⟨a,ha,rfl⟩, by
        change s.point.forward a.point = i
        rw [he,s.point.rightInv]⟩
    · rintro ⟨_,⟨a,ha,rfl⟩,he⟩
      change s.point.forward a.point = i at he
      exact ⟨a,ha,by rw [← he,s.point.leftInv]⟩
  · apply Bool.eq_iff_iff.mpr
    change encode member S (some (.inr ⟨s.point.backward i,⟨s.candidate.backward T,_⟩⟩)) = true ↔ _
    rw [encode_bit,encode_bit]
    constructor
    · rintro ⟨a,ha,he,hv⟩
      exact ⟨relabelVertex member s a,⟨a,ha,rfl⟩,by
        change s.point.forward a.point = i
        rw [he,s.point.rightInv],hv⟩
    · rintro ⟨_,⟨a,ha,rfl⟩,he,hv⟩
      change s.point.forward a.point = i at he
      exact ⟨a,ha,by rw [← he,s.point.leftInv],hv⟩

theorem fibreSimple_flip (E : κ → Bool) (P : α → Bool) (S : Subset (Vertex member))
    (hS : FibreSimple member S) : FibreSimple member (image (flipVertex member E P) S) := by
  rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩ he
  exact congrArg (flipVertex member E P) (hS a b ha hb he)

theorem fibreSimple_relabel (s : Relabel member) (S : Subset (Vertex member))
    (hS : FibreSimple member S) : FibreSimple member (image (relabelVertex member s) S) := by
  rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩ he
  exact congrArg (relabelVertex member s) (hS a b ha hb (s.point.forward_injective he))

theorem codeFlip_encode (E : κ → Bool) (P : α → Bool) (S : Subset (Vertex member))
    (hS : FibreSimple member S) :
    codeFlip member E P (encode member S) =
      encode member (image (flipVertex member E P) S) := by
  classical
  have hp (i : α) : encode member S (some (.inl i)) =
      encode member (image (flipVertex member E P) S) (some (.inl i)) := by
    apply Bool.eq_iff_iff.mpr
    rw [encode_present,encode_present]
    constructor
    · rintro ⟨a,ha,he⟩
      exact ⟨flipVertex member E P a,⟨a,ha,rfl⟩,he⟩
    · rintro ⟨_,⟨a,ha,rfl⟩,he⟩
      exact ⟨a,ha,he⟩
  funext c
  rcases c with _ | (i | ⟨i,⟨T,hT⟩⟩)
  · rfl
  · exact hp i
  · by_cases h : ∃ a, S a ∧ a.point = i
    · obtain ⟨a,ha,rfl⟩ := h
      have hpres := (encode_present member S a.point).2 ⟨a,ha,rfl⟩
      have hbit := encode_bit_at member S hS a ha T hT
      have hbit' := encode_bit_at member (image (flipVertex member E P) S)
        (fibreSimple_flip member E P S hS) (flipVertex member E P a) ⟨a,ha,rfl⟩ T hT
      change (encode member S _ ^^ (encode member S _ && flipBit member E P T a.point)) =
        encode member (image (flipVertex member E P) S) _
      change encode member (image (flipVertex member E P) S) (some (.inr ⟨a.point,⟨T,hT⟩⟩)) =
        (a.val T ^^ flipBit member E P T a.point) at hbit'
      rw [hpres,hbit,hbit']
      rfl
    · have hpres : encode member S (some (.inl i)) = false := by
        cases hh : encode member S (some (.inl i))
        · rfl
        · exact False.elim (h ((encode_present member S i).1 hh))
      have hb (U : Subset (Vertex member)) (hu : encode member U (some (.inl i)) = false) :
          encode member U (some (.inr ⟨i,⟨T,hT⟩⟩)) = false := by
        cases he : encode member U (some (.inr ⟨i,⟨T,hT⟩⟩))
        · rfl
        · obtain ⟨a,ha,hi,_⟩ := (encode_bit member U i T hT).1 he
          have H := (encode_present member U i).2 ⟨a,ha,hi⟩
          rw [hu] at H
          contradiction
      change (encode member S (some (.inr ⟨i,⟨T,hT⟩⟩)) ^^
        (encode member S (some (.inl i)) && flipBit member E P T i)) = _
      rw [hb S hpres, hpres, hb _ ((hp i).symm.trans hpres)]
      rfl

/-- The extension from the ordinary valuation construction, acting on the
entire binary vector space, not merely on the encodings. -/
noncomputable def codeExtension (E : κ → Bool) (P Q : α → Bool)
    (s : Relabel member) (v : CodeVec member) : CodeVec member :=
  codeFlip member E Q (codeRelabel member s (codeFlip member E P v))

theorem codeExtension_add (E : κ → Bool) (P Q : α → Bool) (s : Relabel member)
    (v w : CodeVec member) :
    codeExtension member E P Q s (Cameron.add v w) =
      Cameron.add (codeExtension member E P Q s v) (codeExtension member E P Q s w) := by
  simp only [codeExtension,codeFlip_add,codeRelabel_add]

theorem codeExtension_coherent (E : κ → Bool) (P Q R : α → Bool)
    (p q : Relabel member) (v : CodeVec member) :
    codeExtension member E P R (q.comp p) v =
      codeExtension member E Q R q (codeExtension member E P Q p v) := by
  simp only [codeExtension,codeFlip_involutive,codeRelabel_comp]

theorem codeExtension_encode (E : κ → Bool) (P Q : α → Bool) (s : Relabel member)
    (S : Subset (Vertex member)) (hS : FibreSimple member S) :
    codeExtension member E P Q s (encode member S) =
      encode member (image (extension member E P Q s).forward S) := by
  change _ = encode member (image ((flipVertex member E Q) ∘
    ((relabelVertex member s) ∘ flipVertex member E P)) S)
  rw [image_comp,image_comp]
  unfold codeExtension
  rw [codeFlip_encode member E P S hS,codeRelabel_encode,
    codeFlip_encode member E Q _ (fibreSimple_relabel member s _
      (fibreSimple_flip member E P S hS))]

theorem codeExtension_inverse (E : κ → Bool) (P Q : α → Bool)
    (s : Relabel member) (v : CodeVec member) :
    codeExtension member E Q P s.symm (codeExtension member E P Q s v) = v := by
  simp only [codeExtension,codeFlip_involutive,codeRelabel_inverse]

noncomputable def codeExtensionPerm (E : κ → Bool) (P Q : α → Bool)
    (s : Relabel member) : Permutation (CodeVec member) where
  forward := codeExtension member E P Q s
  backward := codeExtension member E Q P s.symm
  leftInv := codeExtension_inverse member E P Q s
  rightInv := codeExtension_inverse member E Q P s.symm

theorem codeExtension_head (E : κ → Bool) (P Q : α → Bool) (s : Relabel member)
    (v : CodeVec member) :
    codeExtension member E P Q s v none = v none := rfl

theorem codeExtension_empty (E : κ → Bool) (P Q : α → Bool) (s : Relabel member) :
    codeExtension member E P Q s (encode member (fun _ => False)) =
      encode member (fun _ => False) := by
  rw [codeExtension_encode member E P Q s _ (by intro a b ha; contradiction)]
  congr 1
  funext a
  exact propext ⟨by rintro ⟨_,h,_⟩; contradiction,False.elim⟩

theorem codeExtension_zero (E : κ → Bool) (P Q : α → Bool) (s : Relabel member) :
    codeExtension member E P Q s Cameron.zero = Cameron.zero := by
  have H := codeExtension_add member E P Q s Cameron.zero Cameron.zero
  rw [Cameron.add_self,Cameron.add_self] at H
  exact H

theorem codeExtension_nonzero (E : κ → Bool) (P Q : α → Bool) (s : Relabel member)
    (v : CodeVec member) (hv : v ≠ Cameron.zero) :
    codeExtension member E P Q s v ≠ Cameron.zero := by
  intro he
  apply hv
  have H := congrArg (codeExtension member E Q P s.symm) he
  rwa [codeExtension_inverse,codeExtension_zero] at H

/-- It acts on the nonzero vectors used in the binary Steiner system. -/
noncomputable def codePointPerm (E : κ → Bool) (P Q : α → Bool) (s : Relabel member) :
    Permutation (Cameron.Point (CodeCoord member)) where
  forward := fun v => ⟨codeExtension member E P Q s v.val,codeExtension_nonzero member E P Q s v.val v.property⟩
  backward := fun v => ⟨codeExtension member E Q P s.symm v.val,codeExtension_nonzero member E Q P s.symm v.val v.property⟩
  leftInv := fun v => Subtype.ext (codeExtension_inverse member E P Q s v.val)
  rightInv := fun v => Subtype.ext (codeExtension_inverse member E Q P s.symm v.val)

theorem codePoint_edge (E : κ → Bool) (P Q : α → Bool) (s : Relabel member)
    (a b c : Cameron.Point (CodeCoord member))
    (h : (Cameron.binarySystem (CodeCoord member)).edge a b c) :
    (Cameron.binarySystem (CodeCoord member)).edge
      ((codePointPerm member E P Q s).forward a)
      ((codePointPerm member E P Q s).forward b)
      ((codePointPerm member E P Q s).forward c) := by
  refine ⟨fun he => h.1 ((codePointPerm member E P Q s).forward_injective he),?_⟩
  change Cameron.add (codeExtension member E P Q s a.val)
    (codeExtension member E P Q s b.val) = codeExtension member E P Q s c.val
  rw [← codeExtension_add,h.2]

theorem uniformCodeExtension_coherent (ground : List α) (k : Nat) (hn : ground.Nodup)
    (hAll : ∀ i, i ∈ ground) (E : Candidate ground k → Bool) {P Q R : α → Bool}
    (p : Matching.PartialMap P Q) (q : Matching.PartialMap Q R)
    (v : CodeVec (incidence ground k)) :
    codeExtension (incidence ground k) E P R
        (candidateRelabel ground k hn hAll (Matching.extendPermutation ground hn hAll (q.comp p))) v =
      codeExtension (incidence ground k) E Q R
        (candidateRelabel ground k hn hAll (Matching.extendPermutation ground hn hAll q))
        (codeExtension (incidence ground k) E P Q
          (candidateRelabel ground k hn hAll (Matching.extendPermutation ground hn hAll p)) v) := by
  rw [Matching.extendPermutation_comp,candidateRelabel_comp]
  exact codeExtension_coherent _ E P Q R _ _ v

end SteinerEPPA.Parity
