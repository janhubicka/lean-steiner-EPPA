import SteinerEPPA.Cardinality

namespace SteinerEPPA.FiniteSets
variable {α : Type u} [DecidableEq α]

theorem enumBool_iff (L : List α) (f : α → Bool) :
    f ∈ enumBool L ↔ ∀ a ∉ L, f a = false := by
  constructor
  · exact enumBool_off L f
  · intro h
    obtain ⟨g,hg,hag⟩ := enumBool_agrees L f
    have H : g = f := by
      funext a
      by_cases ha : a ∈ L
      · exact hag a ha
      · rw [enumBool_off L g hg a ha,h a ha]
    rwa [H] at hg

def toggle (x : α) (f : α → Bool) (a : α) : Bool :=
  if a = x then !f a else f a

theorem toggle_twice (x : α) (f : α → Bool) : toggle x (toggle x f) = f := by
  funext a
  by_cases h : a = x <;> simp [toggle,h]

theorem toggle_mem (L : List α) (x : α) (hx : x ∈ L) (f : α → Bool)
    (hf : f ∈ enumBool L) : toggle x f ∈ enumBool L := by
  apply (enumBool_iff _ _).mpr
  intro a ha
  have he : a ≠ x := fun he => ha (he ▸ hx)
  simp [toggle,he,enumBool_off L f hf a ha]

theorem toggle_perm (L : List α) (hn : L.Nodup) (x : α) (hx : x ∈ L) :
    ((enumBool L).map (toggle x)).Perm (enumBool L) := by
  have H := enumBool_nodup L hn
  have hm : ((enumBool L).map (toggle x)).Nodup := by
    apply List.Pairwise.map (R := fun a b => a ≠ b)
    · intro a b hab he
      apply hab
      have hh := congrArg (toggle x) he
      simpa only [toggle_twice] using hh
    · exact H
  apply (List.perm_ext_iff_of_nodup hm H).2
  intro f
  constructor
  · rintro hf
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
    exact toggle_mem L x hx g hg
  · intro hf
    exact List.mem_map.mpr ⟨toggle x f,toggle_mem L x hx f hf,toggle_twice x f⟩

omit [DecidableEq α] in
theorem countP_complement (L : List α) (p : α → Bool) :
    L.countP p + L.countP (fun a => !p a) = L.length := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    cases h : p a <;> simp [h] <;> omega

/-- A Boolean predicate toggled by one coordinate is true on exactly half
of all assignments to the finite coordinate list. -/
theorem enumBool_half (L : List α) (hn : L.Nodup) (x : α) (hx : x ∈ L)
    (p : (α → Bool) → Bool) (hp : ∀ f, p (toggle x f) = !p f) :
    (enumBool L).countP p = 2^(L.length-1) := by
  classical
  have H := (toggle_perm L hn x hx).countP_eq p
  rw [List.countP_map] at H
  have he : p ∘ toggle x = (fun f => !p f) := funext hp
  rw [he] at H
  have H' := countP_complement (enumBool L) p
  rw [H,enumBool_length] at H'
  have hl := List.length_pos_of_mem hx
  have hh : L.length = L.length-1+1 := by omega
  rw [hh,Nat.pow_succ] at H'
  omega

end SteinerEPPA.FiniteSets

namespace SteinerEPPA.Parity
variable {α : Type u} {κ : Type v} (member : α → κ → Bool)

/-- Coordinates of all selected valuations in a lift of T. -/
def liftCoords (ground : List α) (C : List κ) (T : κ) : List (α × κ) :=
  (points member ground T).flatMap (fun i => (C.filter (member i)).map (fun U => (i,U)))

theorem mem_liftCoords (ground : List α) (C : List κ) (T : κ) (i : α) (U : κ) :
    (i,U) ∈ liftCoords member ground C T ↔
      i ∈ points member ground T ∧ U ∈ C ∧ member i U = true := by
  simp [liftCoords,List.mem_flatMap,List.mem_map,List.mem_filter]

theorem liftCoords_nodup (ground : List α) (C : List κ) (T : κ)
    (hg : ground.Nodup) (hC : C.Nodup) :
    (liftCoords member ground C T).Nodup := by
  unfold liftCoords
  apply List.pairwise_flatMap.mpr
  constructor
  · intro i _
    apply List.Pairwise.map (R := fun U V => U ≠ V)
    · intro U V hUV he
      exact hUV (congrArg Prod.snd he)
    · exact List.Pairwise.filter _ hC
  · apply List.Pairwise.imp _ (List.Pairwise.filter (fun i => member i T) hg)
    intro i j hij a ha b hb he
    obtain ⟨U,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨V,_,rfl⟩ := List.mem_map.mp hb
    exact hij (congrArg Prod.fst he)

theorem liftCoords_length (ground : List α) (C : List κ) (T : κ) (r : Nat)
    (hr : ∀ i, C.countP (member i) = r) :
    (liftCoords member ground C T).length = (points member ground T).length * r := by
  unfold liftCoords
  rw [List.length_flatMap]
  simp only [List.length_map,← List.countP_eq_length_filter,hr]
  rw [show (fun _ : α => r) = Function.const α r from rfl,List.map_const,List.sum_replicate_nat]

def bitRows (f : α × κ → Bool) : Rows member :=
  fun i => ⟨fun U => if member i U then f (i,U) else false, fun U h => by simp [h]⟩

theorem bitRows_toggle_parity [DecidableEq α] [DecidableEq κ]
    (ground : List α) (hn : ground.Nodup) (E : κ → Bool) (T : κ)
    (i : α) (hi : i ∈ points member ground T) (f : α × κ → Bool) :
    edgeParity member ground E T (bitRows member (FiniteSets.toggle (i,T) f)) =
      !edgeParity member ground E T (bitRows member f) := by
  unfold edgeParity
  have H : ∀ j ∈ points member ground T,
      (bitRows member (FiniteSets.toggle (i,T) f) j).val T =
        ((bitRows member f j).val T ^^ decide (j = i)) := by
    intro j hj
    have hm := (List.mem_filter.mp hj).2
    by_cases h : j = i
    · subst j
      simp [bitRows,FiniteSets.toggle,hm]
    · simp [bitRows,FiniteSets.toggle,hm,h]
  rw [xorSum_congr _ _ _ H,xorSum_xor,xorSum_indicator (points member ground T) i (List.Pairwise.filter _ hn)]
  simp only [hi,decide_true]
  cases E T <;> cases xorSum (fun j => (bitRows member f j).val T) (points member ground T) <;> decide

end SteinerEPPA.Parity

namespace SteinerEPPA.Parity
variable {α : Type u} {κ : Type v} (member : α → κ → Bool)

noncomputable def liftAssignments (ground : List α) (C : List κ) (T : κ) :
    List (α × κ → Bool) := by
  classical
  exact FiniteSets.enumBool (liftCoords member ground C T)

theorem liftAssignments_off (ground : List α) (C : List κ) (T : κ) (f : α × κ → Bool)
    (hf : f ∈ liftAssignments member ground C T) (c : α × κ)
    (hc : c ∉ liftCoords member ground C T) : f c = false := by
  classical
  exact FiniteSets.enumBool_off _ _ hf _ hc

theorem liftAssignments_injective (ground : List α) (C : List κ) (T : κ)
    (f g : α × κ → Bool) (hf : f ∈ liftAssignments member ground C T)
    (hg : g ∈ liftAssignments member ground C T)
    (h : Lift member T (bitRows member f) = Lift member T (bitRows member g)) : f = g := by
  funext c
  obtain ⟨i,U⟩ := c
  by_cases hc : (i,U) ∈ liftCoords member ground C T
  · obtain ⟨hi,_,hU⟩ := (mem_liftCoords member ground C T i U).mp hc
    have H := congrFun (lift_rows_eq member T _ _ h i (List.mem_filter.mp hi).2) U
    simpa [bitRows,hU] using H
  · rw [liftAssignments_off member ground C T f hf _ hc,
      liftAssignments_off member ground C T g hg _ hc]

noncomputable def assignmentEdge (ground : List α) (E : κ → Bool) (T : κ)
    (f : α × κ → Bool) : Option (FamilyPoint (EdgeFamily member ground E)) :=
  if h : edgeParity member ground E T (bitRows member f) = true then
    some ⟨Lift member T (bitRows member f),⟨T,bitRows member f,rfl,h⟩⟩
  else none

theorem assignmentEdge_val (ground : List α) (E : κ → Bool) (T : κ)
    (f : α × κ → Bool) (X : FamilyPoint (EdgeFamily member ground E))
    (h : assignmentEdge member ground E T f = some X) :
    X.val = Lift member T (bitRows member f) := by
  unfold assignmentEdge at h
  split at h
  · exact (congrArg Subtype.val (Option.some.inj h)).symm
  · contradiction

noncomputable def liftEdges (ground : List α) (C : List κ) (E : κ → Bool) (T : κ) :
    List (FamilyPoint (EdgeFamily member ground E)) :=
  (liftAssignments member ground C T).filterMap (assignmentEdge member ground E T)

theorem liftEdges_nodup (ground : List α) (C : List κ) (E : κ → Bool) (T : κ)
    (hn : ground.Nodup) (hC : C.Nodup) :
    (liftEdges member ground C E T).Nodup := by
  classical
  let L := liftAssignments member ground C T
  have H : L.Nodup := FiniteSets.enumBool_nodup _ (liftCoords_nodup member ground C T hn hC)
  have H' : L.Pairwise (fun f g => f ≠ g ∧ f ∈ L ∧ g ∈ L) := by
    apply List.Pairwise.imp_of_mem _ H
    intro f g hf hg hfg
    exact ⟨hfg,hf,hg⟩
  apply List.Pairwise.filterMap _ _ H'
  intro f g ⟨hfg,hf,hg⟩ X hX Y hY he
  apply hfg
  subst Y
  exact liftAssignments_injective member ground C T f g hf hg
    ((assignmentEdge_val member ground E T f X hX).symm.trans
      (assignmentEdge_val member ground E T g X hY))

theorem liftEdges_complete (ground : List α) (C : List κ) (E : κ → Bool)
    (hAll : ∀ i, i ∈ ground) (hC : ∀ U, U ∈ C) (T : κ) (v : Rows member)
    (hp : edgeParity member ground E T v = true) :
    (⟨Lift member T v,⟨T,v,rfl,hp⟩⟩ : FamilyPoint (EdgeFamily member ground E)) ∈
      liftEdges member ground C E T := by
  classical
  obtain ⟨f,hf,hag⟩ := FiniteSets.enumBool_agrees (liftCoords member ground C T)
    (fun c => (v c.1).val c.2)
  have hr : ∀ i, member i T = true → bitRows member f i = v i := by
    intro i hi
    apply Subtype.ext
    funext U
    cases hU : member i U with
    | false => simp [bitRows,hU,(v i).property U hU]
    | true =>
      have hc := (mem_liftCoords member ground C T i U).mpr
        ⟨List.mem_filter.mpr ⟨hAll i,hi⟩,hC U,hU⟩
      simpa [bitRows,hU] using hag (i,U) hc
  have hl : Lift member T (bitRows member f) = Lift member T v := by
    funext a
    apply propext
    constructor <;> rintro ⟨i,hi,he⟩ <;> exact ⟨i,hi,by simpa only [vertexAt,hr i hi] using he⟩
  have hp' : edgeParity member ground E T (bitRows member f) = true := by
    unfold edgeParity at hp ⊢
    rw [xorSum_congr _ _ (fun i => (v i).val T) (fun i hi => by rw [hr i (List.mem_filter.mp hi).2])]
    exact hp
  apply List.mem_filterMap.mpr
  refine ⟨f,hf,?_⟩
  simp only [assignmentEdge,hp',dite_eq_left,Option.some.injEq]
  exact Subtype.ext hl

theorem liftEdges_length (ground : List α) (C : List κ) (E : κ → Bool) (T : κ)
    (hn : ground.Nodup) (hC : C.Nodup) (hT : T ∈ C)
    (i : α) (hi : i ∈ points member ground T) :
    (liftEdges member ground C E T).length = 2^((liftCoords member ground C T).length-1) := by
  classical
  unfold liftEdges liftAssignments
  rw [List.length_filterMap_eq_countP]
  have he : (fun f => (assignmentEdge member ground E T f).isSome) =
      fun f => edgeParity member ground E T (bitRows member f) := by
    funext f
    cases h : edgeParity member ground E T (bitRows member f) <;> simp [assignmentEdge,h]
  rw [he]
  apply FiniteSets.enumBool_half _ (liftCoords_nodup member ground C T hn hC) (i,T)
    ((mem_liftCoords member ground C T i T).mpr ⟨hi,hT,(List.mem_filter.mp hi).2⟩)
  exact bitRows_toggle_parity member ground hn E T i hi

end SteinerEPPA.Parity

namespace SteinerEPPA.Parity
variable {α : Type u}

/-- The actual hyperedges of the ordinary parity valuation witness. -/
noncomputable def edgeEnum (ground : List α) (k : Nat) (E : Candidate ground k → Bool) :
    List (FamilyPoint (EdgeFamily (incidence ground k) ground E)) :=
  (candidateEnum ground k).flatMap (liftEdges (incidence ground k) ground (candidateEnum ground k) E)

theorem edgeEnum_nodup (ground : List α) (k : Nat) (E : Candidate ground k → Bool)
    (hn : ground.Nodup) : (edgeEnum ground k E).Nodup := by
  let C := candidateEnum ground k
  unfold edgeEnum
  apply List.pairwise_flatMap.mpr
  constructor
  · intro T _
    exact liftEdges_nodup _ _ _ _ _ hn (candidateEnum_nodup ground k)
  · apply List.Pairwise.imp _ (candidateEnum_nodup ground k)
    intro T U hTU X hX Y hY he
    apply hTU
    subst Y
    obtain ⟨f,_,hf⟩ := List.mem_filterMap.mp hX
    obtain ⟨g,_,hg⟩ := List.mem_filterMap.mp hY
    exact lift_candidate_eq ground k T U _ _
      ((assignmentEdge_val _ _ _ T f X hf).symm.trans (assignmentEdge_val _ _ _ U g X hg))

theorem edgeEnum_complete (ground : List α) (k : Nat) (E : Candidate ground k → Bool)
    (hAll : ∀ i, i ∈ ground) (X : FamilyPoint (EdgeFamily (incidence ground k) ground E)) :
    X ∈ edgeEnum ground k E := by
  obtain ⟨X,⟨T,v,rfl,hp⟩⟩ := X
  apply List.mem_flatMap.mpr
  refine ⟨T,candidateEnum_complete ground k hAll T,?_⟩
  exact liftEdges_complete _ _ _ _ hAll (candidateEnum_complete ground k hAll) T v hp

/-- Exact edge count of the actual ordinary valuation hypergraph, for k>0. -/
theorem edgeEnum_length (ground : List α) (k : Nat) (E : Candidate ground k → Bool)
    (hn : ground.Nodup) (hAll : ∀ i, i ∈ ground) (hk : 0 < k) :
    (edgeEnum ground k E).length =
      SizeArithmetic.choose ground.length k * 2^(k*SizeArithmetic.choose (ground.length-1) (k-1)-1) := by
  let C := candidateEnum ground k
  let r := SizeArithmetic.choose (ground.length-1) (k-1)
  have he (T : Candidate ground k) :
      (liftEdges (incidence ground k) ground C E T).length = 2^(k*r-1) := by
    have hlen : (points (incidence ground k) ground T).length = k := by
      unfold points
      rw [← List.countP_eq_length_filter]
      exact T.property
    have hpos : 0 < (points (incidence ground k) ground T).length := by omega
    obtain ⟨i,hi⟩ := List.exists_mem_of_length_pos hpos
    rw [liftEdges_length _ _ _ _ _ hn (candidateEnum_nodup ground k)
      (candidateEnum_complete ground k hAll T) i hi,
      liftCoords_length _ _ _ _ r (candidateEnum_incident_count ground k hn hAll hk),hlen]
  unfold edgeEnum
  rw [List.length_flatMap,show (fun T => _) = Function.const (Candidate ground k) (2^(k*r-1)) from funext he,
    List.map_const,List.sum_replicate_nat,candidateEnum_length ground k hn]

/-- An exhaustive duplicate-free enumeration, identifying the actual
cardinality with the displayed formula, not merely an upper bound. -/
theorem ordinary_edge_cardinality (ground : List α) (k : Nat) (E : Candidate ground k → Bool)
    (hn : ground.Nodup) (hAll : ∀ i, i ∈ ground) (hk : 0 < k) :
    ∃ L : List (FamilyPoint (EdgeFamily (incidence ground k) ground E)),
      L.Nodup ∧ (∀ X, X ∈ L) ∧
        L.length = SizeArithmetic.choose ground.length k *
          2^(k*SizeArithmetic.choose (ground.length-1) (k-1)-1) :=
  ⟨edgeEnum ground k E,edgeEnum_nodup ground k E hn,edgeEnum_complete ground k E hAll,
    edgeEnum_length ground k E hn hAll hk⟩

end SteinerEPPA.Parity

namespace SteinerEPPA.System.Prepared
open Parity
variable {α : Type u} {M : System α} (d : M.Prepared)

theorem ordinaryWitness_cardinality :
    let m := d.closedList.length
    ∃ L : List (FamilyPoint d.B), L.Nodup ∧ (∀ X, X ∈ L) ∧
      L.length = SizeArithmetic.choose m d.k * 2^(d.k*SizeArithmetic.choose (m-1) (d.k-1)-1) := by
  obtain ⟨L,hn,hL,hlen⟩ := ordinary_edge_cardinality d.indices d.k d.F d.indices_nodup d.indices_all d.k_pos
  refine ⟨L,hn,hL,?_⟩
  calc
    L.length = SizeArithmetic.choose d.indices.length d.k * 2^(d.k*SizeArithmetic.choose (d.indices.length-1) (d.k-1)-1) := hlen
    _ = _ := by have H : d.indices.length = d.closedList.length := List.length_finRange; rw [H]

/-- The order of the concrete complete product is less than the fourth
power of the actual cardinality of the partial witness. -/
theorem smaller_witness_cardinality (hm : 5 ≤ d.closedList.length)
    (hk : d.k < d.closedList.length) (hmajority : d.closedList.length < 2*d.k) :
    ∃ (L : List (FamilyPoint d.B)) (P : List d.SmallPoint),
      L.Nodup ∧ (∀ X, X ∈ L) ∧ (∀ x, x ∈ P) ∧ P.length < L.length^4 := by
  obtain ⟨L,hn,hL,hlen⟩ := d.ordinaryWitness_cardinality
  obtain ⟨P,hP,hbound⟩ := d.smallSystem_formula_order_bound hm hk hmajority
  exact ⟨L,P,hn,hL,hP,by rw [hlen]; exact hbound⟩

end SteinerEPPA.System.Prepared

namespace SteinerEPPA.Parity
variable {α : Type u}

/-- The uniform hypergraph lemma, including its exact size assertion. -/
theorem ordinary_uniform_coherent_eppa_with_size (ground : List α) (k : Nat) (hn : ground.Nodup)
    (hAll : ∀ i, i ∈ ground) (E : Candidate ground k → Bool) (hk : 0 < k) :
    ∃ (J : Type u) (B : Subset (Subset J)) (embed : α → J)
      (extend : ∀ (P Q : α → Bool), Matching.PartialMap P Q → Permutation J),
      (∃ L : List J, ∀ j, j ∈ L) ∧
      (∃ L : List (FamilyPoint B), L.Nodup ∧ (∀ X, X ∈ L) ∧
        L.length = SizeArithmetic.choose ground.length k * 2^(k*SizeArithmetic.choose (ground.length-1) (k-1)-1)) ∧
      Function.Injective embed ∧
      (∀ X, B X → ∃ L : List J, L.Nodup ∧ L.length = k ∧ (∀ j, X j ↔ j ∈ L)) ∧
      (∀ T : Candidate ground k, B (image embed (fun i => T.val i = true)) ↔ E T = true) ∧
      (∀ P Q p, PartialIso ground k E p →
        (∀ X, B (image (extend P Q p).forward X) ↔ B X) ∧
        (∀ i, P i = true → (extend P Q p).forward (embed i) = embed (p.forward i))) ∧
      (∀ P Q R p q j, (extend P R (q.comp p)).forward j = (extend Q R q).forward ((extend P Q p).forward j)) ∧
      (∀ P Q p q, (∀ i, P i = true → p.forward i = q.forward i) → extend P Q p = extend P Q q) := by
  refine ⟨Vertex (incidence ground k), EdgeFamily (incidence ground k) ground E,
    baseVertex (incidence ground k), (fun P Q p => uniformExtension ground k hn hAll E p), ?_,
    ordinary_edge_cardinality ground k E hn hAll hk,
    baseVertex_injective _, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨vertexEnum (incidence ground k) ground (candidateEnum ground k),
      vertexEnum_complete _ _ _ hAll (candidateEnum_complete ground k hAll)⟩
  · intro X hX
    obtain ⟨T, v, rfl, _⟩ := hX
    exact ⟨liftList ground k T v, liftList_nodup ground k T v hn, liftList_length ground k T v,
      fun j => (mem_liftList ground k T v hAll j).symm⟩
  · intro T
    rw [image_base, edgeFamily_base_iff]
  · intro P Q p hp
    exact ⟨uniformExtension_automorphism ground k hn hAll E p hp,
      uniformExtension_extends ground k hn hAll E p⟩
  · intro P Q R p q j
    exact uniformExtension_coherent ground k hn hAll E p q j
  · intro P Q p q h
    exact uniformExtension_congr ground k hn hAll E p q h

end SteinerEPPA.Parity

namespace SteinerEPPA.System
open Parity SizeArithmetic
variable {α : Type u} (M : System α)

/-- Choose precisely the balanced list from the manuscript's algorithm. -/
noncomputable def canonicalPrepared (ground : List α) (hn : ground.Nodup)
    (hAll : ∀ x, x ∈ ground) (x₀ : α) : M.Prepared :=
  ⟨ground,hn,hAll,x₀,M.balancedList ground,M.balancedList_all ground hAll,M.balancedList_equal ground hAll⟩

/-- The actual canonical partial witness, including its exact order
and its coherent extension structure in one statement. -/
theorem canonical_partial_witness_with_size (ground : List α) (hn : ground.Nodup)
    (hAll : ∀ x, x ∈ ground) (x₀ : α) :
    let d := M.canonicalPrepared ground hn hAll x₀
    let m := d.closedList.length
    M.IsCoherentWitness (FamilyPoint.system d.B) d.embed (fun _ _ p => d.extend p) ∧
      ∃ L : List (FamilyPoint d.B), L.Nodup ∧ (∀ X, X ∈ L) ∧
        L.length = SizeArithmetic.choose m d.k * 2^(d.k*SizeArithmetic.choose (m-1) (d.k-1)-1) := by
  let d := M.canonicalPrepared ground hn hAll x₀
  exact ⟨d.coherentWitness,d.ordinaryWitness_cardinality⟩

theorem canonical_ordinary_bound (ground : List α) (hn : ground.Nodup)
    (hAll : ∀ x, x ∈ ground) (x₀ : α) :
    let d := M.canonicalPrepared ground hn hAll x₀
    ∃ L : List (FamilyPoint d.B), L.Nodup ∧ (∀ X, X ∈ L) ∧
      L.length ≤ 2^(2^(6*factorial ground.length)) := by
  let d := M.canonicalPrepared ground hn hAll x₀
  obtain ⟨L,hL,hAllL,hsize⟩ := d.ordinaryWitness_cardinality
  have hn' := List.length_pos_of_mem (hAll x₀)
  have hk : d.k ≤ d.closedList.length := List.countP_le_length
  have hm : 1 ≤ d.closedList.length := Nat.le_trans d.k_pos hk
  have hb : d.closedList.length ≤ 3*factorial ground.length :=
    Nat.le_of_lt (balancedList_factorial_readable M ground hAll hn')
  exact ⟨L,hL,hAllL,by rw [hsize]; exact ordinary_formula_bound_factorial _ _ _ hm hk hb⟩

theorem canonical_ordinary_complete_bound (ground : List α) (hn : ground.Nodup)
    (hAll : ∀ x, x ∈ ground) (x₀ : α) (hM : M.Complete) :
    let d := M.canonicalPrepared ground hn hAll x₀
    let h := (ground.length+1).log2
    ∃ L : List (FamilyPoint d.B), L.Nodup ∧ (∀ X, X ∈ L) ∧
      L.length ≤ 2^(2^(2^(h*(h+3)/2+1))) := by
  let d := M.canonicalPrepared ground hn hAll x₀
  obtain ⟨L,hL,hAllL,hsize⟩ := d.ordinaryWitness_cardinality
  have hk : d.k ≤ d.closedList.length := List.countP_le_length
  have hm : 1 ≤ d.closedList.length := Nat.le_trans d.k_pos hk
  exact ⟨L,hL,hAllL,by rw [hsize]; exact ordinary_formula_bound_complete _ _ _ hm hk (M.balancedList_complete_bound ground hn hAll hM)⟩

theorem canonical_smaller_witness_cardinality (ground : List α) (hn : ground.Nodup)
    (hAll : ∀ x, x ∈ ground) (x₀ : α) (hM : M.Complete) (hn3 : 3 ≤ ground.length) :
    let d := M.canonicalPrepared ground hn hAll x₀
    ∃ (L : List (FamilyPoint d.B)) (P : List d.SmallPoint),
      L.Nodup ∧ (∀ X, X ∈ L) ∧ (∀ x, x ∈ P) ∧ P.length < L.length^4 := by
  let d := M.canonicalPrepared ground hn hAll x₀
  have hm : ground.length+2 ≤ d.closedList.length := M.balancedList_min_length ground hn hAll (by omega)
  exact d.smaller_witness_cardinality (by omega)
    (M.balancedList_support_lt_length ground hAll x₀)
    (M.balancedList_support_majority ground hn hAll hM hn3 x₀)

end SteinerEPPA.System
