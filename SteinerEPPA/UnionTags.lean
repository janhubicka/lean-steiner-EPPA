import SteinerEPPA.WitnessBounds

namespace SteinerEPPA.FamilyPoint

variable {ι : Type v} {B : Subset (Subset ι)}

/-- The union of the three represented sets of a triple. -/
def tripleUnion (X Y Z : FamilyPoint B) : Subset ι := Union (Union X.val Y.val) Z.val

/-- All three pairwise unions coincide with the triple union. -/
theorem tripleUnion_pair (X Y Z : FamilyPoint B) (h : Edge X Y Z) :
    tripleUnion X Y Z = Union X.val Y.val := by
  funext i
  apply propext
  constructor
  · intro hi
    rcases hi with hi | hi
    · exact hi
    · exact (h.2.1 Z).2 (Or.inr (Or.inr rfl)) hi
  · exact Or.inl

theorem tripleUnion_rotate (X Y Z : FamilyPoint B) :
    tripleUnion X Y Z = tripleUnion Y Z X := by
  funext i
  apply propext
  change ((X.val i ∨ Y.val i) ∨ Z.val i) ↔ ((Y.val i ∨ Z.val i) ∨ X.val i)
  constructor
  · rintro ((hx | hy) | hz)
    · exact Or.inr hx
    · exact Or.inl (Or.inl hy)
    · exact Or.inl (Or.inr hz)
  · rintro ((hy | hz) | hx)
    · exact Or.inl (Or.inr hy)
    · exact Or.inr hz
    · exact Or.inl (Or.inl hx)

/-- Every point of the union belongs to at least two of the three members. -/
theorem tripleUnion_two (X Y Z : FamilyPoint B) (h : Edge X Y Z) (i : ι) :
    tripleUnion X Y Z i →
      (X.val i ∧ Y.val i) ∨ (Y.val i ∧ Z.val i) ∨ (Z.val i ∧ X.val i) := by
  intro hi
  have hxy : Union X.val Y.val i := by rwa [tripleUnion_pair X Y Z h] at hi
  have hyz : Union Y.val Z.val i := by
    rwa [tripleUnion_rotate X Y Z,tripleUnion_pair Y Z X (edge_rotate h)] at hi
  have hzx : Union Z.val X.val i := by
    rwa [tripleUnion_rotate X Y Z,tripleUnion_rotate Y Z X,
      tripleUnion_pair Z X Y (edge_rotate (edge_rotate h))] at hi
  change X.val i ∨ Y.val i at hxy
  change Y.val i ∨ Z.val i at hyz
  change Z.val i ∨ X.val i at hzx
  grind

/-- Any two points in the triple union occur together in one constituent
member. This is the one-point-per-fibre implication needed for coding. -/
theorem tripleUnion_pair_member (X Y Z : FamilyPoint B) (h : Edge X Y Z) (i j : ι)
    (hi : tripleUnion X Y Z i) (hj : tripleUnion X Y Z j) :
    (X.val i ∧ X.val j) ∨ (Y.val i ∧ Y.val j) ∨ (Z.val i ∧ Z.val j) := by
  have hi' := tripleUnion_two X Y Z h i hi
  have hj' := tripleUnion_two X Y Z h j hj
  grind

/-- The union of a triple determines its three member vertices. -/
theorem tripleUnion_covers (X Y Z : FamilyPoint B) (h : Edge X Y Z) (W : FamilyPoint B) :
    Included W.val (tripleUnion X Y Z) ↔ W = X ∨ W = Y ∨ W = Z := by
  rw [tripleUnion_pair X Y Z h]
  exact h.2.1 W

theorem tripleUnion_identifies (X Y Z X' Y' Z' : FamilyPoint B)
    (h : Edge X Y Z) (h' : Edge X' Y' Z')
    (he : tripleUnion X Y Z = tripleUnion X' Y' Z') (W : FamilyPoint B) :
    (W = X ∨ W = Y ∨ W = Z) ↔ (W = X' ∨ W = Y' ∨ W = Z') := by
  rw [← tripleUnion_covers X Y Z h W,← tripleUnion_covers X' Y' Z' h' W,he]

end SteinerEPPA.FamilyPoint

namespace SteinerEPPA.Parity

variable {α : Type u} {κ : Type v} (member : α → κ → Bool)

/-- A set of valuation vertices has at most one point in each ground fibre. -/
def FibreSimple (S : Subset (Vertex member)) : Prop :=
  ∀ a b, S a → S b → a.point = b.point → a = b

theorem lift_fibreSimple (T : κ) (v : Rows member) : FibreSimple member (Lift member T v) := by
  rintro a b ⟨i,hi,rfl⟩ ⟨j,hj,rfl⟩ he
  change i = j at he
  subst j
  rfl

theorem edgeFamily_fibreSimple (ground : List α) (E : κ → Bool) (S : Subset (Vertex member))
    (h : EdgeFamily member ground E S) : FibreSimple member S := by
  obtain ⟨T,v,rfl,_⟩ := h
  exact lift_fibreSimple member T v

theorem tripleUnion_fibreSimple {B : Subset (Subset (Vertex member))}
    (hB : ∀ S, B S → FibreSimple member S)
    (X Y Z : FamilyPoint B) (h : FamilyPoint.Edge X Y Z) :
    FibreSimple member (FamilyPoint.tripleUnion X Y Z) := by
  intro a b ha hb he
  rcases FamilyPoint.tripleUnion_pair_member X Y Z h a b ha hb with H | H | H
  · exact hB X.val X.property a b H.1 H.2 he
  · exact hB Y.val Y.property a b H.1 H.2 he
  · exact hB Z.val Z.property a b H.1 H.2 he

/-- The incidence-restricted binary coordinates of the paper's encoding:
a leading coordinate, one presence bit per ground point, and one
valuation bit per incident candidate. -/
abbrev CodeCoord := Option (Sum α (Σ i : α, {T : κ // member i T = true}))

noncomputable def encode (S : Subset (Vertex member)) : Cameron.Vec (CodeCoord member) := by
  classical
  exact fun
    | none => true
    | some (.inl i) => decide (∃ a, S a ∧ a.point = i)
    | some (.inr ⟨i,T⟩) => decide (∃ a, S a ∧ a.point = i ∧ a.val T.val = true)

theorem encode_head (S : Subset (Vertex member)) : encode member S none = true := rfl

theorem encode_present (S : Subset (Vertex member)) (i : α) :
    encode member S (some (.inl i)) = true ↔ ∃ a, S a ∧ a.point = i := by
  classical
  simp [encode]

theorem encode_bit (S : Subset (Vertex member)) (i : α) (T : κ) (hT : member i T = true) :
    encode member S (some (.inr ⟨i,⟨T,hT⟩⟩)) = true ↔
      ∃ a, S a ∧ a.point = i ∧ a.val T = true := by
  classical
  simp [encode]

/-- At a present fibre, the bit of the code is exactly that of its
unique valuation vertex. -/
theorem encode_bit_at (S : Subset (Vertex member)) (hS : FibreSimple member S)
    (a : Vertex member) (ha : S a) (T : κ) (hT : member a.point T = true) :
    encode member S (some (.inr ⟨a.point,⟨T,hT⟩⟩)) = a.val T := by
  apply Bool.eq_iff_iff.mpr
  rw [encode_bit]
  constructor
  · rintro ⟨b,hb,he,hv⟩
    exact (hS b a hb ha he) ▸ hv
  · intro hv
    exact ⟨a,ha,rfl,hv⟩

theorem bitCoord_congr (i j : α) (he : i = j) (T : κ)
    (hi : member i T = true) (hj : member j T = true) :
    (some (.inr ⟨i,⟨T,hi⟩⟩) : CodeCoord member) = some (.inr ⟨j,⟨T,hj⟩⟩) := by
  subst j
  rfl


/-- The binary encoding is injective on sets with at most one point in
each fibre, including all vertices of the witness and all triple unions. -/
theorem encode_injective_fibreSimple (S U : Subset (Vertex member))
    (hS : FibreSimple member S) (hU : FibreSimple member U)
    (he : encode member S = encode member U) : S = U := by
  have hincl (S U : Subset (Vertex member)) (hS : FibreSimple member S) (hU : FibreSimple member U)
      (he : encode member S = encode member U) : Included S U := by
    intro a ha
    have H := (encode_present member S a.point).2 ⟨a,ha,rfl⟩
    rw [he] at H
    obtain ⟨b,hb,hb'⟩ := (encode_present member U a.point).1 H
    have hab : b = a := by
      apply Vertex.ext hb'
      funext T
      cases hT : member a.point T
      · exact (b.off T (hb' ▸ hT)).trans (a.off T hT).symm
      · have hbT : member b.point T = true := hb' ▸ hT
        have h₁ := encode_bit_at member S hS a ha T hT
        have h₂ := encode_bit_at member U hU b hb T hbT
        have hcoord : (some (.inr ⟨b.point,⟨T,hbT⟩⟩) : CodeCoord member) =
            some (.inr ⟨a.point,⟨T,hT⟩⟩) :=
          bitCoord_congr member b.point a.point hb' T hbT hT
        rw [hcoord,← he,h₁] at h₂
        exact h₂.symm
    exact hab ▸ hb
  funext a
  exact propext ⟨fun h => hincl S U hS hU he h,fun h => hincl U S hU hS he.symm h⟩

/-- The union tag of a triple determines the triple as an unordered
set of member vertices. -/
theorem triple_tag_identifies {B : Subset (Subset (Vertex member))}
    (hB : ∀ S, B S → FibreSimple member S)
    (X Y Z X' Y' Z' : FamilyPoint B)
    (h : FamilyPoint.Edge X Y Z) (h' : FamilyPoint.Edge X' Y' Z')
    (he : encode member (FamilyPoint.tripleUnion X Y Z) =
      encode member (FamilyPoint.tripleUnion X' Y' Z')) (W : FamilyPoint B) :
    (W = X ∨ W = Y ∨ W = Z) ↔ (W = X' ∨ W = Y' ∨ W = Z') :=
  FamilyPoint.tripleUnion_identifies X Y Z X' Y' Z' h h'
    (encode_injective_fibreSimple member _ _ (tripleUnion_fibreSimple member hB X Y Z h)
      (tripleUnion_fibreSimple member hB X' Y' Z' h') he) W

theorem triple_tag_ne_empty {B : Subset (Subset (Vertex member))}
    (hB : ∀ S, B S → FibreSimple member S)
    (X Y Z : FamilyPoint B) (h : FamilyPoint.Edge X Y Z) :
    encode member (FamilyPoint.tripleUnion X Y Z) ≠ encode member (fun _ => False) := by
  intro he
  have H := encode_injective_fibreSimple member _ _
    (tripleUnion_fibreSimple member hB X Y Z h) (by intro a b ha; contradiction) he
  have hX : ∀ a, ¬ X.val a := by
    intro a ha
    have hh : FamilyPoint.tripleUnion X Y Z a := Or.inl (Or.inl ha)
    rw [H] at hh
    exact hh
  have hY : ∀ a, ¬ Y.val a := by
    intro a ha
    have hh : FamilyPoint.tripleUnion X Y Z a := Or.inl (Or.inr ha)
    rw [H] at hh
    exact hh
  apply h.1.1
  apply Subtype.ext
  funext a
  exact propext ⟨fun ha => False.elim (hX a ha),fun ha => False.elim (hY a ha)⟩

end SteinerEPPA.Parity
