import SteinerEPPA.TaggedAction

namespace SteinerEPPA.FamilyPoint

open Parity

variable {ι : Type u} {B : Subset (Subset ι)}

theorem tripleUnion_swap (X Y Z : FamilyPoint B) :
    tripleUnion X Y Z = tripleUnion Y X Z := by
  funext i
  apply propext
  change ((X.val i ∨ Y.val i) ∨ Z.val i) ↔ ((Y.val i ∨ X.val i) ∨ Z.val i)
  grind

theorem tripleUnion_image (p : Permutation ι) (hp : ∀ X, B (image p.forward X) ↔ B X)
    (X Y Z : FamilyPoint B) :
    image p.forward (tripleUnion X Y Z) =
      tripleUnion ((perm p hp).forward X) ((perm p hp).forward Y) ((perm p hp).forward Z) := by
  funext j
  apply propext
  change (∃ i, ((X.val i ∨ Y.val i) ∨ Z.val i) ∧ p.forward i = j) ↔
    (((∃ i, X.val i ∧ p.forward i = j) ∨ (∃ i, Y.val i ∧ p.forward i = j)) ∨
      (∃ i, Z.val i ∧ p.forward i = j))
  constructor
  · rintro ⟨i,((hx | hy) | hz),rfl⟩
    · exact Or.inl (Or.inl ⟨i,hx,rfl⟩)
    · exact Or.inl (Or.inr ⟨i,hy,rfl⟩)
    · exact Or.inr ⟨i,hz,rfl⟩
  · rintro ((⟨i,hx,rfl⟩ | ⟨i,hy,rfl⟩) | ⟨i,hz,rfl⟩)
    · exact ⟨i,Or.inl (Or.inl hx),rfl⟩
    · exact ⟨i,Or.inl (Or.inr hy),rfl⟩
    · exact ⟨i,Or.inr hz,rfl⟩

end SteinerEPPA.FamilyPoint

namespace SteinerEPPA.Parity

variable {α : Type u} {κ : Type v} (member : α → κ → Bool)

/-- Codes have leading bit one, so they are genuine points of the
nonzero-vector Steiner system. -/
noncomputable def encodePoint (S : Subset (Vertex member)) : Cameron.Point (CodeCoord member) :=
  ⟨encode member S,by
    intro he
    have H := congrFun he none
    change true = false at H
    contradiction⟩

/-- The actual binary tags from the manuscript satisfy the hypotheses of
the tagged product construction. -/
noncomputable def familyData (B : Subset (Subset (Vertex member)))
    (hB : ∀ S, B S → FibreSimple member S) :
    TaggedProduct.Data (FamilyPoint.system B) (CodeCoord member) where
  head := none
  embed := fun X => encodePoint member X.val
  embed_inj := by
    intro X Y h
    exact Subtype.ext (encode_injective_fibreSimple member X.val Y.val
      (hB X.val X.property) (hB Y.val Y.property) (congrArg Subtype.val h))
  embed_head := fun _ => rfl
  o := encodePoint member (fun _ => False)
  tag := fun X Y Z => encodePoint member (FamilyPoint.tripleUnion X Y Z)
  tag_ne_o := by
    intro X Y Z h he
    exact triple_tag_ne_empty member hB X Y Z h (congrArg Subtype.val he)
  tag_swap := by
    intro X Y Z h
    exact congrArg (encodePoint member) (FamilyPoint.tripleUnion_swap X Y Z)
  tag_rotate := by
    intro X Y Z h
    exact congrArg (encodePoint member) (FamilyPoint.tripleUnion_rotate X Y Z)
  tag_identifies := by
    intro X Y Z X' Y' Z' h h' he W
    exact triple_tag_identifies member hB X Y Z X' Y' Z' h h'
      (congrArg Subtype.val he) W

theorem codePoint_edge_iff (E : κ → Bool) (P Q : α → Bool) (s : Relabel member)
    (a b c : Cameron.Point (CodeCoord member)) :
    (Cameron.binarySystem (CodeCoord member)).edge
      ((codePointPerm member E P Q s).forward a)
      ((codePointPerm member E P Q s).forward b)
      ((codePointPerm member E P Q s).forward c) ↔
    (Cameron.binarySystem (CodeCoord member)).edge a b c := by
  constructor
  · intro h
    have H := codePoint_edge member E Q P s.symm _ _ _ h
    change (Cameron.binarySystem (CodeCoord member)).edge
      ((codePointPerm member E P Q s).backward ((codePointPerm member E P Q s).forward a))
      ((codePointPerm member E P Q s).backward ((codePointPerm member E P Q s).forward b))
      ((codePointPerm member E P Q s).backward ((codePointPerm member E P Q s).forward c)) at H
    simpa only [(codePointPerm member E P Q s).leftInv] using H
  · exact codePoint_edge member E P Q s a b c

noncomputable def familyAuto (B : Subset (Subset (Vertex member))) (E : κ → Bool)
    (P Q : α → Bool) (s : Relabel member)
    (hp : ∀ X, B (image (extension member E P Q s).forward X) ↔ B X) :
    (FamilyPoint.system B).Automorphism where
  toPermutation := FamilyPoint.perm (extension member E P Q s) hp
  edge_iff := FamilyPoint.perm_edge_iff (extension member E P Q s) hp

/-- The actual valuation extension acts on the tagged product exactly by
the linear action on both coordinates. -/
noncomputable def familyAction (B : Subset (Subset (Vertex member)))
    (hB : ∀ S, B S → FibreSimple member S) (E : κ → Bool) (P Q : α → Bool)
    (s : Relabel member)
    (hp : ∀ X, B (image (extension member E P Q s).forward X) ↔ B X) :
    (familyData member B hB).Action (familyAuto member B E P Q s hp) where
  perm := codePointPerm member E P Q s
  binary_iff := codePoint_edge_iff member E P Q s
  embed_map X := by
    apply Subtype.ext
    exact codeExtension_encode member E P Q s X.val (hB X.val X.property)
  o_fixed := Subtype.ext (codeExtension_empty member E P Q s)
  tag_map := by
    intro X Y Z h
    apply Subtype.ext
    change codeExtension member E P Q s (encode member (FamilyPoint.tripleUnion X Y Z)) = _
    rw [codeExtension_encode member E P Q s _ (tripleUnion_fibreSimple member hB X Y Z h),
      FamilyPoint.tripleUnion_image (extension member E P Q s) hp]
    rfl

/-- Exhaustive enumeration of the genuine incidence-restricted coordinate
type, as used in the dimension d of the paper. -/
noncomputable def codeCoordEnum (ground : List α) (candidates : List κ) : List (CodeCoord member) :=
  none :: (ground.map (fun i => some (.inl i))) ++
    ground.flatMap (fun i => candidates.filterMap (fun T => if h : member i T = true then
      some (some (.inr ⟨i,⟨T,h⟩⟩)) else none))

theorem codeCoordEnum_complete (ground : List α) (candidates : List κ)
    (hG : ∀ i, i ∈ ground) (hC : ∀ T, T ∈ candidates) (x : CodeCoord member) :
    x ∈ codeCoordEnum member ground candidates := by
  rcases x with _ | (i | ⟨i,⟨T,hT⟩⟩)
  · simp [codeCoordEnum]
  · have H : some (.inl i) ∈ ground.map (fun i => (some (.inl i) : CodeCoord member)) :=
      List.mem_map.mpr ⟨i,hG i,rfl⟩
    simp only [codeCoordEnum,List.cons_append,List.mem_cons,List.mem_append]
    exact Or.inr (Or.inl H)
  · simp only [codeCoordEnum,List.cons_append,List.mem_cons,List.mem_append]
    apply Or.inr
    apply Or.inr
    apply List.mem_flatMap.mpr
    refine ⟨i,hG i,?_⟩
    apply List.mem_filterMap.mpr
    exact ⟨T,hC T,by simp [hT]⟩

end SteinerEPPA.Parity

namespace SteinerEPPA.System.Prepared

open Parity

variable {α : Type u} {M : System α} (d : M.Prepared)

abbrev SmallCoord := CodeCoord (incidence d.indices d.k)
abbrev SmallPoint := Cameron.Point d.SmallCoord × Cameron.Point d.SmallCoord

noncomputable def taggedData : TaggedProduct.Data (FamilyPoint.system d.B) d.SmallCoord :=
  familyData (incidence d.indices d.k) d.B (fun S h => edgeFamily_fibreSimple _ _ _ S h)

noncomputable def smallSystem : System d.SmallPoint := d.taggedData.completed

noncomputable def smallEmbed (x : α) : d.SmallPoint := d.taggedData.represented (d.embed x)

theorem smallEmbed_injective : Function.Injective d.smallEmbed := fun _ _ he =>
  d.embed_injective (d.taggedData.represented_injective he)

theorem smallEmbed_edge_iff (x y z : α) :
    d.smallSystem.edge (d.smallEmbed x) (d.smallEmbed y) (d.smallEmbed z) ↔ M.edge x y z :=
  (d.taggedData.completed_induced (d.embed x) (d.embed y) (d.embed z)).trans (d.embed_edge_iff x y z)

theorem smallSystem_complete : d.smallSystem.Complete := d.taggedData.completed_complete

variable {D E H : M.ClosedCode}

noncomputable def smallAction (p : M.PartialAuto D E) :
    d.taggedData.Action (⟨d.extend p,d.extend_edge_iff p⟩ : (FamilyPoint.system d.B).Automorphism) :=
  familyAction (incidence d.indices d.k) d.B (fun S h => edgeFamily_fibreSimple _ _ _ S h)
    d.F (M.unionCode d.closedList D) (M.unionCode d.closedList E)
    (candidateRelabel d.indices d.k d.indices_nodup d.indices_all
      (Matching.extendPermutation d.indices d.indices_nodup d.indices_all
        (p.supportMap d.ground d.nodup d.allGround d.closedList d.balanced)))
    (d.ordinaryExtend_preserves p)

noncomputable def smallExtend (p : M.PartialAuto D E) : d.smallSystem.Automorphism :=
  (d.smallAction p).completedAuto

theorem smallExtend_on (p : M.PartialAuto D E) (x : α) (hx : D.val x = true) :
    (d.smallExtend p).forward (d.smallEmbed x) = d.smallEmbed (p.forward x) := by
  change (d.smallAction p).completedAuto.forward (d.taggedData.represented (d.embed x)) =
    d.taggedData.represented (d.embed (p.forward x))
  rw [(d.smallAction p).completedAuto_on]
  exact congrArg d.taggedData.represented (d.extend_on p x hx)

theorem smallExtend_coherent (p : M.PartialAuto D E) (q : M.PartialAuto E H) (X : d.SmallPoint) :
    (d.smallExtend (q.comp p)).forward X = (d.smallExtend q).forward ((d.smallExtend p).forward X) := by
  apply Prod.ext <;> apply Subtype.ext <;>
    change codeExtension (incidence d.indices d.k) d.F _ _ _ _ = codeExtension (incidence d.indices d.k) d.F _ _ _ (codeExtension (incidence d.indices d.k) d.F _ _ _ _)
  all_goals
    rw [PartialAuto.supportMap_comp]
    exact uniformCodeExtension_coherent d.indices d.k d.indices_nodup d.indices_all d.F _ _ _

theorem smallExtend_congr (p q : M.PartialAuto D E)
    (h : ∀ x, D.val x = true → p.forward x = q.forward x) (X : d.SmallPoint) :
    (d.smallExtend p).forward X = (d.smallExtend q).forward X := by
  have he := p.supportMap_congr d.ground d.nodup d.allGround d.closedList d.balanced q h
  apply Prod.ext <;> apply Subtype.ext
  all_goals
    change codeExtension (incidence d.indices d.k) d.F _ _ _ _ = codeExtension (incidence d.indices d.k) d.F _ _ _ _
    rw [he]

theorem smallSystem_finite : ∃ L : List d.SmallPoint, ∀ x, x ∈ L := by
  let G := codeCoordEnum (incidence d.indices d.k) d.indices (candidateEnum d.indices d.k)
  have hG := codeCoordEnum_complete (incidence d.indices d.k) d.indices (candidateEnum d.indices d.k)
    d.indices_all (candidateEnum_complete _ _ d.indices_all)
  let P := Cameron.pointEnum G
  have hP := Cameron.pointEnum_complete G hG
  refine ⟨P.flatMap (fun a => P.map (fun b => (a,b))),?_⟩
  rintro ⟨a,b⟩
  exact List.mem_flatMap.mpr ⟨a,hP a,List.mem_map.mpr ⟨b,hP b,rfl⟩⟩

/-- Section 5's actual smaller complete witness, with the original coherent
choices of automorphisms. No size claim is included yet. -/
theorem smaller_witness (hM : M.Complete) :
    d.smallSystem.Complete ∧ M.IsCoherentWitness d.smallSystem d.smallEmbed
      (fun _ _ p => (d.smallExtend p).toPermutation) := by
  refine ⟨d.smallSystem_complete,d.smallSystem_finite,d.smallEmbed_injective,d.smallEmbed_edge_iff,
    M.complete_image_closed _ _ hM d.smallEmbed_edge_iff,?_ ,?_ ,?_ ,?_⟩
  · intro D E p x y z
    exact (d.smallExtend p).edge_iff x y z
  · intro D E p x hx
    exact d.smallExtend_on p x hx
  · intro D E H p q x
    exact d.smallExtend_coherent p q x
  · intro D E p q h x
    exact d.smallExtend_congr p q h x

end SteinerEPPA.System.Prepared
