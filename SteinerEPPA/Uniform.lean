import SteinerEPPA.Ordinary
import SteinerEPPA.FiniteSets

namespace SteinerEPPA.Parity

variable {α : Type u}

/-- The actual k-element candidate subsets of the finite ground. -/
abbrev Candidate (ground : List α) (k : Nat) := {T : α → Bool // ground.countP T = k}

def incidence (ground : List α) (k : Nat) (i : α) (T : Candidate ground k) : Bool := T.val i

def candidateMap (ground : List α) (k : Nat) (hn : ground.Nodup) (hAll : ∀ i, i ∈ ground)
    (p : Permutation α) (T : Candidate ground k) : Candidate ground k :=
  ⟨T.val ∘ p.backward, by
    have H := (p.symm.map_ground_perm ground hn hAll).countP_eq T.val
    rw [List.countP_map] at H
    exact H.trans T.property⟩

def candidatePerm (ground : List α) (k : Nat) (hn : ground.Nodup) (hAll : ∀ i, i ∈ ground)
    (p : Permutation α) : Permutation (Candidate ground k) where
  forward := candidateMap ground k hn hAll p
  backward := candidateMap ground k hn hAll p.symm
  leftInv := fun T => by
    apply Subtype.ext
    funext i
    change T.val (p.backward (p.forward i)) = T.val i
    rw [p.leftInv]
  rightInv := fun T => by
    apply Subtype.ext
    funext i
    change T.val (p.forward (p.backward i)) = T.val i
    rw [p.rightInv]

/-- Every permutation of the ground relabels the uniform candidates. -/
def candidateRelabel (ground : List α) (k : Nat) (hn : ground.Nodup) (hAll : ∀ i, i ∈ ground)
    (p : Permutation α) : Relabel (incidence ground k) :=
  ⟨p, candidatePerm ground k hn hAll p, fun i T => by
    change T.val (p.backward (p.forward i)) = T.val i
    rw [p.leftInv]⟩

theorem candidateRelabel_comp (ground : List α) (k : Nat) (hn : ground.Nodup)
    (hAll : ∀ i, i ∈ ground) (p q : Permutation α) :
    candidateRelabel ground k hn hAll (q.comp p) =
      (candidateRelabel ground k hn hAll q).comp (candidateRelabel ground k hn hAll p) := rfl

/-- Finiteness of the actual set of k-subsets, by finite Boolean enumeration. -/
noncomputable def candidateEnum (ground : List α) (k : Nat) : List (Candidate ground k) := by
  classical
  exact FiniteSets.dedup ((FiniteSets.enumBool ground).filterMap
    (fun p => if h : ground.countP p = k then some ⟨p,h⟩ else none))

theorem candidateEnum_complete (ground : List α) (k : Nat) (hAll : ∀ i, i ∈ ground)
    (T : Candidate ground k) : T ∈ candidateEnum ground k := by
  classical
  unfold candidateEnum
  apply (FiniteSets.mem_dedup _ _).2
  apply List.mem_filterMap.mpr
  refine ⟨T.val, FiniteSets.enumBool_complete ground hAll T.val, ?_⟩
  simp [T.property]

/-- Every vertex of the valuation witness occurs in this finite list. -/
noncomputable def vertexEnum {κ : Type v} (member : α → κ → Bool)
    (ground : List α) (candidates : List κ) : List (Vertex member) := by
  classical
  exact ground.flatMap (fun i => (FiniteSets.enumBool candidates).filterMap
    (fun f => if h : ∀ T, member i T = false → f T = false then some ⟨i,f,h⟩ else none))

theorem vertexEnum_complete {κ : Type v} (member : α → κ → Bool)
    (ground : List α) (candidates : List κ) (ha : ∀ i, i ∈ ground) (hc : ∀ T, T ∈ candidates)
    (a : Vertex member) : a ∈ vertexEnum member ground candidates := by
  classical
  unfold vertexEnum
  apply List.mem_flatMap.mpr
  refine ⟨a.point, ha _, ?_⟩
  apply List.mem_filterMap.mpr
  refine ⟨a.val, FiniteSets.enumBool_complete candidates hc a.val, ?_⟩
  have he : (⟨a.point, a.val, a.off⟩ : Vertex member) = a := rfl
  split
  · exact congrArg some he
  · rename_i hn
    exact False.elim (hn a.off)

theorem vertexAt_injective {κ : Type v} (member : α → κ → Bool) (v : Rows member) :
    Function.Injective (vertexAt member v) := by
  intro i j h
  exact congrArg Vertex.point h

def liftList (ground : List α) (k : Nat) (T : Candidate ground k)
    (v : Rows (incidence ground k)) : List (Vertex (incidence ground k)) :=
  (points (incidence ground k) ground T).map (vertexAt (incidence ground k) v)

theorem mem_liftList (ground : List α) (k : Nat) (T : Candidate ground k)
    (v : Rows (incidence ground k)) (hAll : ∀ i, i ∈ ground) (a : Vertex (incidence ground k)) :
    a ∈ liftList ground k T v ↔ Lift (incidence ground k) T v a := by
  unfold liftList Lift points
  rw [List.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, (List.mem_filter.mp hi).2, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, List.mem_filter.mpr ⟨hAll i, hi⟩, rfl⟩

theorem liftList_nodup (ground : List α) (k : Nat) (T : Candidate ground k)
    (v : Rows (incidence ground k)) (hn : ground.Nodup) : (liftList ground k T v).Nodup :=
  List.Pairwise.map _ (fun _ _ hne he => hne (vertexAt_injective _ _ he)) (List.Pairwise.filter _ hn)

theorem liftList_length (ground : List α) (k : Nat) (T : Candidate ground k)
    (v : Rows (incidence ground k)) : (liftList ground k T v).length = k := by
  unfold liftList points
  rw [List.length_map, ← List.countP_eq_length_filter]
  exact T.property

/-- The projection of a lift is precisely its candidate. -/
theorem lift_projection {κ : Type v} (member : α → κ → Bool) (T : κ) (v : Rows member) (i : α) :
    (∃ a, Lift member T v a ∧ a.point = i) ↔ member i T = true := by
  constructor
  · rintro ⟨a, ⟨j, hj, rfl⟩, he⟩
    exact he ▸ hj
  · intro hi
    exact ⟨vertexAt member v i, ⟨i, hi, rfl⟩, rfl⟩

/-- Equality of lifts of k-subsets implies equality of their candidates. -/
theorem lift_candidate_eq (ground : List α) (k : Nat) (T U : Candidate ground k)
    (v w : Rows (incidence ground k)) (h : Lift (incidence ground k) T v = Lift (incidence ground k) U w) : T = U := by
  apply Subtype.ext
  funext i
  have H := (lift_projection (incidence ground k) T v i).symm.trans
    ((by rw [h] : (∃ a, Lift (incidence ground k) T v a ∧ a.point = i) ↔
      (∃ a, Lift (incidence ground k) U w a ∧ a.point = i)).trans
      (lift_projection (incidence ground k) U w i))
  change T.val i = true ↔ U.val i = true at H
  cases hT : T.val i <;> cases hU : U.val i <;> simp_all

/-- Equality of lifts forces all the chosen valuations on their candidate
points to agree. -/
theorem lift_rows_eq {κ : Type v} (member : α → κ → Bool) (T : κ) (v w : Rows member)
    (h : Lift member T v = Lift member T w) (i : α) (hi : member i T = true) :
    (v i).val = (w i).val := by
  have hb : Lift member T v (vertexAt member v i) := ⟨i, hi, rfl⟩
  rw [h] at hb
  obtain ⟨j, _, he⟩ := hb
  have hj : i = j := congrArg Vertex.point he
  subst j
  exact congrArg Vertex.val he

/-- The zero-valuation copy of the ground induces exactly the input family. -/
theorem edgeFamily_base_iff (ground : List α) (k : Nat) (E : Candidate ground k → Bool)
    (T : Candidate ground k) :
    EdgeFamily (incidence ground k) ground E (Lift (incidence ground k) T (zeroValuation _)) ↔ E T = true := by
  constructor
  · rintro ⟨U, v, h, hp⟩
    have he := lift_candidate_eq ground k T U (zeroValuation _) v h
    subst U
    have H : xorSum (fun i => (v i).val T) (points (incidence ground k) ground T) = false := by
      calc
        _ = xorSum (fun _ => false) (points (incidence ground k) ground T) := by
          apply xorSum_congr
          intro i hi
          have H := lift_rows_eq (incidence ground k) T (zeroValuation _) v h i (List.mem_filter.mp hi).2
          exact (congrArg (fun f => f T) H).symm
        _ = false := xorSum_zero _
    unfold edgeParity at hp
    rwa [H, Bool.xor_false] at hp
  · intro h
    exact ⟨T, zeroValuation _, rfl, (edgeParity_zero _ ground E T).trans h⟩

/-- The base lift is just the set-theoretic image of the candidate. -/
theorem image_base (ground : List α) (k : Nat) (T : Candidate ground k) :
    image (baseVertex (incidence ground k)) (fun i => T.val i = true) =
      Lift (incidence ground k) T (zeroValuation _) := by
  funext a; apply propext
  constructor
  · rintro ⟨i, hi, he⟩
    exact ⟨i, hi, he.symm⟩
  · rintro ⟨i, hi, he⟩
    exact ⟨i, hi, he.symm⟩

end SteinerEPPA.Parity
