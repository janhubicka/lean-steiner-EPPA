import SteinerEPPA.Pasch

namespace SteinerEPPA.Cameron

variable {α : Type u}

abbrev Vec (α : Type u) := α → Bool
def zero : Vec α := fun _ => false
def add (v w : Vec α) : Vec α := fun x => v x ^^ w x
abbrev Point (α : Type u) := {v : Vec α // v ≠ zero}

theorem add_comm (v w : Vec α) : add v w = add w v := by
  funext x; exact Bool.xor_comm _ _
theorem add_left_cancel (v w : Vec α) : add v (add v w) = w := by
  funext x; change (v x ^^ (v x ^^ w x)) = w x
  rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
theorem add_self (v : Vec α) : add v v = zero := by
  funext x; exact Bool.xor_self _
theorem add_eq_zero (v w : Vec α) : add v w = zero ↔ v = w := by
  constructor
  · intro h
    have H := congrArg (add v) h
    rw [add_left_cancel] at H
    exact H.trans (by funext x; exact Bool.xor_false _)
      |>.symm
  · rintro rfl; exact add_self _

/-- The projective binary Steiner system on the nonzero Boolean vectors. -/
def binarySystem (α : Type u) : System (Point α) where
  edge a b c := a ≠ b ∧ add a.val b.val = c.val
  distinct := by
    intro a b c ⟨hab,h⟩
    refine ⟨hab,?_,?_⟩
    · intro he; subst c
      have hh := congrArg (add b.val) h
      rw [add_comm a.val b.val, add_left_cancel, add_self] at hh
      exact a.property hh
    · intro he; subst c
      have hh := congrArg (add a.val) h
      rw [add_left_cancel, add_self] at hh
      exact b.property hh
  swap := by
    intro a b c ⟨hab,h⟩
    exact ⟨hab.symm,(add_comm _ _).trans h⟩
  rotate := by
    intro a b c ⟨hab,h⟩
    refine ⟨?_,?_⟩
    · intro he; subst c
      have hh := congrArg (add b.val) h
      rw [add_comm a.val b.val, add_left_cancel, add_self] at hh
      exact a.property hh
    · rw [← h, add_comm a.val b.val, add_left_cancel]
  unique := by
    intro a b c d h h'
    exact Subtype.ext (h.2.symm.trans h'.2)

theorem binary_complete : (binarySystem α).Complete := by
  intro a b h
  have hn : add a.val b.val ≠ zero := fun he => h (Subtype.ext ((add_eq_zero _ _).1 he))
  exact ⟨⟨add a.val b.val,hn⟩,h,rfl⟩

noncomputable def unit (a : α) : Point α := by
  classical
  refine ⟨fun x => decide (x = a), ?_⟩
  intro h
  have he := congrFun h a
  simp [zero] at he

theorem unit_at (a x : α) : (unit a).val x = true ↔ x = a := by
  classical
  simp [unit]

theorem unit_injective : Function.Injective (unit : α → Point α) := by
  intro a b h
  exact ((unit_at b a).1 (h ▸ (unit_at a a).2 rfl))

/-- The six Pasch points, viewed by their incidences with the three basis
vectors. This table is independent of the ambient finite type. -/
def mask (i : Fin 6) (j : Fin 3) : Bool :=
  if i = 0 then j == 0 else if i = 1 then j == 1 else if i = 2 then j == 2
  else if i = 3 then j == 0 || j == 1 else if i = 4 then j == 0 || j == 2
  else j == 1 || j == 2

theorem mask_nonzero : ∀ i, ∃ j, mask i j = true := by decide
theorem mask_injective : ∀ i j, (∀ t, mask i t = mask j t) → i = j := by decide
theorem mask_old_add : ∀ i j k, Pasch.old i j k → ∀ t, (mask i t ^^ mask j t) = mask k t := by decide

noncomputable def code (a b c : α) (i : Fin 6) : Vec α := by
  classical
  exact fun x => if x = a then mask i 0 else if x = b then mask i 1 else if x = c then mask i 2 else false

theorem code_a (a b c : α) (i : Fin 6) : code a b c i a = mask i 0 := by
  classical
  simp [code]
theorem code_b (a b c : α) (hab : a ≠ b) (i : Fin 6) : code a b c i b = mask i 1 := by
  classical
  simp [code,hab.symm]
theorem code_c (a b c : α) (hbc : b ≠ c) (hca : c ≠ a) (i : Fin 6) :
    code a b c i c = mask i 2 := by
  classical
  simp [code,hca,hbc.symm]

theorem code_outside (a b c x : α) (i : Fin 6) (ha : x ≠ a) (hb : x ≠ b) (hc : x ≠ c) :
    code a b c i x = false := by
  classical
  simp [code,ha,hb,hc]

theorem code_support (a b c x : α) (i : Fin 6) :
    code a b c i x = true → x = a ∨ x = b ∨ x = c := by
  classical
  intro h
  by_cases ha : x = a
  · exact Or.inl ha
  by_cases hb : x = b
  · exact Or.inr (Or.inl hb)
  by_cases hc : x = c
  · exact Or.inr (Or.inr hc)
  rw [code_outside a b c x i ha hb hc] at h
  contradiction

theorem code_nonzero (a b c : α) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) (i : Fin 6) :
    code a b c i ≠ zero := by
  intro h
  obtain ⟨j,hj⟩ := mask_nonzero i
  have hcase : j = 0 ∨ j = 1 ∨ j = 2 := by
    have H : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
    exact H j
  rcases hcase with rfl | rfl | rfl
  · have he := congrFun h a; rw [code_a, hj] at he; contradiction
  · have he := congrFun h b; rw [code_b a b c hab, hj] at he; contradiction
  · have he := congrFun h c; rw [code_c a b c hbc hca, hj] at he; contradiction

theorem code_injective (a b c : α) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    Function.Injective (code a b c) := by
  intro i j h
  apply mask_injective i j
  intro t
  have H : ∀ t : Fin 3, t = 0 ∨ t = 1 ∨ t = 2 := by decide
  rcases H t with rfl | rfl | rfl
  · simpa only [code_a] using congrFun h a
  · simpa only [code_b a b c hab] using congrFun h b
  · simpa only [code_c a b c hbc hca] using congrFun h c

theorem code_old_add (a b c : α) (i j k : Fin 6) (h : Pasch.old i j k) :
    add (code a b c i) (code a b c j) = code a b c k := by
  classical
  funext x
  unfold add code
  by_cases ha : x = a
  · simp only [ite_eq_left ha]
    exact mask_old_add i j k h 0
  by_cases hb : x = b
  · simp only [ite_eq_right ha, ite_eq_left hb]
    exact mask_old_add i j k h 1
  by_cases hc : x = c
  · simp only [ite_eq_right ha, ite_eq_right hb, ite_eq_left hc]
    exact mask_old_add i j k h 2
  simp [ha,hb,hc]

noncomputable def block (M : System α) (a b c : α) (h : M.edge a b c) :
    Pasch.Block (binarySystem α) where
  point := fun i => ⟨code a b c i, code_nonzero a b c (M.distinct h).1 (M.distinct h).2.1 (M.distinct h).2.2 i⟩
  injective := by
    intro i j hi
    exact code_injective a b c (M.distinct h).1 (M.distinct h).2.1 (M.distinct h).2.2 (congrArg Subtype.val hi)
  old_edge := by
    intro i j k he
    exact ⟨fun hh => (Pasch.old_distinct i j k he).1
      (code_injective a b c (M.distinct h).1 (M.distinct h).2.1 (M.distinct h).2.2 (congrArg Subtype.val hh)),
      code_old_add a b c i j k he⟩

def Blocks (M : System α) : Subset (Pasch.Block (binarySystem α)) :=
  fun B => ∃ (a b c : α) (h : M.edge a b c), B = block M a b c h

/-- Reindexings of the six points under the generators of permutations
of the three original vertices. -/
def swapIndex (i : Fin 6) : Fin 6 :=
  if i = 0 then 1 else if i = 1 then 0 else if i = 4 then 5 else if i = 5 then 4 else i

def rotateIndex (i : Fin 6) : Fin 6 :=
  if i = 0 then 1 else if i = 1 then 2 else if i = 2 then 0
  else if i = 3 then 5 else if i = 4 then 3 else 4

theorem swap_mask : ∀ i, mask (swapIndex i) 0 = mask i 1 ∧
    mask (swapIndex i) 1 = mask i 0 ∧ mask (swapIndex i) 2 = mask i 2 := by decide
theorem rotate_mask : ∀ i, mask (rotateIndex i) 0 = mask i 2 ∧
    mask (rotateIndex i) 1 = mask i 0 ∧ mask (rotateIndex i) 2 = mask i 1 := by decide
theorem swap_new : ∀ i j k, Pasch.new i j k → Pasch.new (swapIndex i) (swapIndex j) (swapIndex k) := by decide
theorem rotate_new : ∀ i j k, Pasch.new i j k → Pasch.new (rotateIndex i) (rotateIndex j) (rotateIndex k) := by decide

theorem code_swap (a b c : α) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) (i : Fin 6) :
    code a b c (swapIndex i) = code b a c i := by
  funext x
  by_cases ha : x = a
  · subst x; rw [code_a, code_b b a c hab.symm]; exact (swap_mask i).1
  by_cases hb : x = b
  · subst x; rw [code_b a b c hab, code_a]; exact (swap_mask i).2.1
  by_cases hc : x = c
  · subst x; rw [code_c a b c hbc hca, code_c b a c hca.symm hbc.symm]; exact (swap_mask i).2.2
  rw [code_outside a b c x _ ha hb hc, code_outside b a c x _ hb ha hc]

theorem code_rotate (a b c : α) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) (i : Fin 6) :
    code a b c (rotateIndex i) = code b c a i := by
  funext x
  by_cases ha : x = a
  · subst x; rw [code_a, code_c b c a hca hab]; exact (rotate_mask i).1
  by_cases hb : x = b
  · subst x; rw [code_b a b c hab, code_a]; exact (rotate_mask i).2.1
  by_cases hc : x = c
  · subst x; rw [code_c a b c hbc hca, code_b b c a hbc]; exact (rotate_mask i).2.2
  rw [code_outside a b c x _ ha hb hc, code_outside b c a x _ hb hc ha]

variable (M : System α)

theorem block_swap_point {a b c : α} (h : M.edge a b c) (i : Fin 6) :
    (block M a b c h).point (swapIndex i) = (block M b a c (M.swap h)).point i :=
  Subtype.ext (code_swap a b c (M.distinct h).1 (M.distinct h).2.1 (M.distinct h).2.2 i)

theorem block_rotate_point {a b c : α} (h : M.edge a b c) (i : Fin 6) :
    (block M a b c h).point (rotateIndex i) = (block M b c a (M.rotate h)).point i :=
  Subtype.ext (code_rotate a b c (M.distinct h).1 (M.distinct h).2.1 (M.distinct h).2.2 i)

theorem new_swap_back {a b c : α} (h : M.edge a b c) {X Y Z : Point α} :
    (block M b a c (M.swap h)).Lift Pasch.new X Y Z →
      (block M a b c h).Lift Pasch.new X Y Z := by
  rintro ⟨i,j,k,he,hi,hj,hk⟩
  exact ⟨swapIndex i,swapIndex j,swapIndex k,swap_new i j k he,
    (block_swap_point M h i).trans hi,(block_swap_point M h j).trans hj,(block_swap_point M h k).trans hk⟩

theorem new_rotate_back {a b c : α} (h : M.edge a b c) {X Y Z : Point α} :
    (block M b c a (M.rotate h)).Lift Pasch.new X Y Z →
      (block M a b c h).Lift Pasch.new X Y Z := by
  rintro ⟨i,j,k,he,hi,hj,hk⟩
  exact ⟨rotateIndex i,rotateIndex j,rotateIndex k,rotate_new i j k he,
    (block_rotate_point M h i).trans hi,(block_rotate_point M h j).trans hj,(block_rotate_point M h k).trans hk⟩

theorem new_swap_iff {a b c : α} (h : M.edge a b c) (X Y Z : Point α) :
    (block M a b c h).Lift Pasch.new X Y Z ↔
      (block M b a c (M.swap h)).Lift Pasch.new X Y Z :=
  ⟨new_swap_back M (M.swap h),new_swap_back M h⟩

theorem new_rotate_iff {a b c : α} (h : M.edge a b c) (X Y Z : Point α) :
    (block M a b c h).Lift Pasch.new X Y Z ↔
      (block M b c a (M.rotate h)).Lift Pasch.new X Y Z :=
  ⟨fun H => new_rotate_back M (M.rotate h) (new_rotate_back M (M.rotate (M.rotate h)) H),
    new_rotate_back M h⟩

/-- Reorient an original edge to begin with any two distinct vertices of
that edge without changing the new side of its trade. -/
theorem reorient {a b c x y : α} (h : M.edge a b c)
    (hx : x = a ∨ x = b ∨ x = c) (hy : y = a ∨ y = b ∨ y = c) (hxy : x ≠ y) :
    ∃ (z : α) (hz : M.edge x y z), ∀ X Y Z,
      (block M a b c h).Lift Pasch.new X Y Z ↔ (block M x y z hz).Lift Pasch.new X Y Z := by
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  · exact False.elim (hxy rfl)
  · exact ⟨c,h,fun _ _ _ => Iff.rfl⟩
  · exact ⟨b,M.reverse h,fun X Y Z => (new_swap_iff M h X Y Z).trans (new_rotate_iff M (M.swap h) X Y Z)⟩
  · exact ⟨c,M.swap h,new_swap_iff M h⟩
  · exact False.elim (hxy rfl)
  · exact ⟨a,M.rotate h,new_rotate_iff M h⟩
  · exact ⟨b,M.rotate (M.rotate h),fun X Y Z => (new_rotate_iff M h X Y Z).trans (new_rotate_iff M (M.rotate h) X Y Z)⟩
  · exact ⟨a,M.swap (M.rotate h),fun X Y Z => (new_rotate_iff M h X Y Z).trans (new_swap_iff M (M.rotate h) X Y Z)⟩
  · exact False.elim (hxy rfl)

/-- Two different nonzero vectors have at least two coordinates in their
combined supports. -/
theorem two_support_points (X Y : Point α) (h : X ≠ Y) :
    ∃ x y, x ≠ y ∧ (X.val x = true ∨ Y.val x = true) ∧ (X.val y = true ∨ Y.val y = true) := by
  classical
  have hn : ∃ x, X.val x ≠ Y.val x := by
    apply Classical.byContradiction
    intro hn
    apply h
    apply Subtype.ext
    funext x
    exact Classical.byContradiction (fun h => hn ⟨x,h⟩)
  obtain ⟨x,hx⟩ := hn
  cases hX : X.val x <;> cases hY : Y.val x
  · exact False.elim (hx (hX.trans hY.symm))
  · have hY' : ∃ y, X.val y = true := by
      apply Classical.byContradiction
      intro hh
      apply X.property
      funext y
      cases hy : X.val y
      · rfl
      · exact False.elim (hh ⟨y,hy⟩)
    obtain ⟨y,hy⟩ := hY'
    exact ⟨x,y,fun he => by subst y; exact Bool.noConfusion (hX.symm.trans hy),Or.inr hY,Or.inl hy⟩
  · have hX' : ∃ y, Y.val y = true := by
      apply Classical.byContradiction
      intro hh
      apply Y.property
      funext y
      cases hy : Y.val y
      · rfl
      · exact False.elim (hh ⟨y,hy⟩)
    obtain ⟨y,hy⟩ := hX'
    exact ⟨x,y,fun he => by subst y; exact Bool.noConfusion (hY.symm.trans hy),Or.inl hX,Or.inr hy⟩
  · exact False.elim (hx (hX.trans hY.symm))

theorem common_support {a b c : α} (h : M.edge a b c) {X Y Z : Point α}
    (hXYZ : (block M a b c h).Lift Pasch.new X Y Z) (t : α) :
    X.val t = true ∨ Y.val t = true → t = a ∨ t = b ∨ t = c := by
  obtain ⟨i,j,k,he,hi,hj,hk⟩ := hXYZ
  intro ht
  rcases ht with ht | ht
  · exact code_support a b c t i ((congrArg (fun p : Point α => p.val t) hi).trans ht)
  · exact code_support a b c t j ((congrArg (fun p : Point α => p.val t) hj).trans ht)

/-- Different unordered source triples cannot have a shared covered pair.
Different orderings of the same source triple make exactly the same trade. -/
theorem blocks_compatible : Pasch.Compatible (binarySystem α) (Blocks M) := by
  intro B C hB hC X Y Z W hXYZ hXYW
  obtain ⟨a,b,c,he,rfl⟩ := hB
  obtain ⟨d,e,f,hf,rfl⟩ := hC
  have hXY := ((block M a b c he).lift_distinct Pasch.new Pasch.new_distinct hXYZ).1
  obtain ⟨x,y,hxy,hx,hy⟩ := two_support_points X Y hXY
  obtain ⟨z,hz,hz'⟩ := reorient M he (common_support M he hXYZ x hx) (common_support M he hXYZ y hy) hxy
  obtain ⟨w,hw,hw'⟩ := reorient M hf (common_support M hf hXYW x hx) (common_support M hf hXYW y hy) hxy
  have H := M.unique hz hw
  subst w
  exact (block M x y z hz).lift_new_unique ((hz' X Y Z).1 hXYZ) ((hw' X Y W).1 hXYW)

noncomputable def completion : System (Point α) :=
  Pasch.switch (binarySystem α) (Blocks M) (blocks_compatible M)

theorem completion_complete : (completion M).Complete :=
  Pasch.switch_complete _ _ _ binary_complete

theorem code_unit_a (a b c : α) : code a b c 0 = (unit a).val := by
  classical
  funext x
  by_cases ha : x = a
  · subst x; simp [code,mask,unit]
  · simp [code,mask,unit,ha]

theorem code_unit_b (a b c : α) (hab : a ≠ b) : code a b c 1 = (unit b).val := by
  classical
  funext x
  by_cases ha : x = a
  · subst x; simp [code,mask,unit,hab]
  by_cases hb : x = b
  · subst x; simp [code,mask,unit,hab.symm]
  · simp [code,mask,unit,ha,hb]

theorem code_unit_c (a b c : α) (hbc : b ≠ c) (hca : c ≠ a) : code a b c 2 = (unit c).val := by
  classical
  funext x
  by_cases ha : x = a
  · subst x; simp [code,mask,unit,hca.symm]
  by_cases hb : x = b
  · subst x; simp [code,mask,unit,ha,hbc]
  by_cases hc : x = c
  · subst x; simp [code,mask,unit,hca,hbc.symm]
  · simp [code,unit,ha,hb,hc]

theorem block_unit_a {a b c : α} (h : M.edge a b c) :
    (block M a b c h).point 0 = unit a := Subtype.ext (code_unit_a a b c)
theorem block_unit_b {a b c : α} (h : M.edge a b c) :
    (block M a b c h).point 1 = unit b := Subtype.ext (code_unit_b a b c (M.distinct h).1)
theorem block_unit_c {a b c : α} (h : M.edge a b c) :
    (block M a b c h).point 2 = unit c := Subtype.ext (code_unit_c a b c (M.distinct h).2.1 (M.distinct h).2.2)

theorem block_unit_member {a b c : α} (h : M.edge a b c) (i : Fin 6) (x : α)
    (hi : (block M a b c h).point i = unit x) : x = a ∨ x = b ∨ x = c := by
  have H := congrArg Subtype.val hi
  have hx : (unit x).val x = true := (unit_at x x).2 rfl
  change code a b c i = (unit x).val at H
  exact code_support a b c x i ((congrFun H x).trans hx)

theorem input_edge_of_members {a b c x y z : α} (h : M.edge a b c)
    (hx : x = a ∨ x = b ∨ x = c) (hy : y = a ∨ y = b ∨ y = c) (hz : z = a ∨ z = b ∨ z = c)
    (hxy : x ≠ y) (hyz : y ≠ z) (hzx : z ≠ x) : M.edge x y z := by
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl
  all_goals first
    | exact False.elim (hxy rfl)
    | exact False.elim (hyz rfl)
    | exact False.elim (hzx rfl)
    | exact h
    | exact M.swap h
    | exact M.rotate h
    | exact M.reverse h
    | exact M.rotate (M.rotate h)
    | exact M.swap (M.rotate h)

theorem binary_no_unit_edge (x y z : α) :
    ¬ (binarySystem α).edge (unit x) (unit y) (unit z) := by
  classical
  rintro ⟨hne,h⟩
  have hxy : x ≠ y := fun he => hne (congrArg unit he)
  have heX := congrFun h x
  have heY := congrFun h y
  have huXX := (unit_at x x).2 rfl
  have huYY := (unit_at y y).2 rfl
  have huXY : (unit y).val x = false := Bool.eq_false_iff.mpr (fun he => hxy ((unit_at y x).1 he))
  have huYX : (unit x).val y = false := Bool.eq_false_iff.mpr (fun he => hxy ((unit_at x y).1 he).symm)
  change ((unit x).val x ^^ (unit y).val x) = (unit z).val x at heX
  change ((unit x).val y ^^ (unit y).val y) = (unit z).val y at heY
  rw [huXX,huXY] at heX
  rw [huYX,huYY] at heY
  exact hxy (((unit_at z x).1 heX.symm).trans ((unit_at z y).1 heY.symm).symm)

/-- The completion induces precisely the original triples on the unit
vectors. Uncovered original pairs are completed outside that copy. -/
theorem completion_induced (x y z : α) :
    (completion M).edge (unit x) (unit y) (unit z) ↔ M.edge x y z := by
  constructor
  · intro h
    have H := (completion M).distinct h
    have hxy : x ≠ y := fun he => H.1 (congrArg unit he)
    have hyz : y ≠ z := fun he => H.2.1 (congrArg unit he)
    have hzx : z ≠ x := fun he => H.2.2 (congrArg unit he)
    rcases h with ⟨he,_⟩ | ⟨B,hB,hB'⟩
    · exact False.elim (binary_no_unit_edge x y z he)
    · obtain ⟨a,b,c,he,rfl⟩ := hB
      obtain ⟨i,j,k,_,hi,hj,hk⟩ := hB'
      exact input_edge_of_members M he (block_unit_member M he i x hi)
        (block_unit_member M he j y hj) (block_unit_member M he k z hk) hxy hyz hzx
  · intro h
    right
    exact ⟨block M x y z h,⟨x,y,z,h,rfl⟩,0,1,2,by decide,block_unit_a M h,block_unit_b M h,block_unit_c M h⟩


/-- Permuting coordinates preserves nonzero vectors and binary addition. -/
def relabel (p : Permutation α) (v : Vec α) : Vec α := v ∘ p.backward

theorem relabel_inverse (p : Permutation α) (v : Vec α) :
    relabel p.symm (relabel p v) = v := by
  funext x
  exact congrArg v (p.leftInv x)

theorem relabel_nonzero (p : Permutation α) (v : Point α) :
    relabel p v.val ≠ zero := by
  intro h
  have H := congrArg (relabel p.symm) h
  rw [relabel_inverse] at H
  exact v.property H

def pointPerm (p : Permutation α) : Permutation (Point α) where
  forward := fun v => ⟨relabel p v.val, relabel_nonzero p v⟩
  backward := fun v => ⟨relabel p.symm v.val, relabel_nonzero p.symm v⟩
  leftInv := fun v => Subtype.ext (relabel_inverse p v.val)
  rightInv := fun v => Subtype.ext (relabel_inverse p.symm v.val)

theorem pointPerm_unit (p : Permutation α) (x : α) :
    (pointPerm p).forward (unit x) = unit (p.forward x) := by
  apply Subtype.ext
  funext y
  apply Bool.eq_iff_iff.mpr
  change (unit x).val (p.backward y) = true ↔ (unit (p.forward x)).val y = true
  rw [unit_at,unit_at]
  constructor
  · intro h
    exact (p.rightInv y).symm.trans (congrArg p.forward h)
  · intro h
    rw [h,p.leftInv]

theorem backward_eq_iff (p : Permutation α) (x a : α) :
    p.backward x = a ↔ x = p.forward a := by
  constructor
  · intro h; exact (p.rightInv x).symm.trans (congrArg p.forward h)
  · intro h; rw [h,p.leftInv]

theorem relabel_code (p : Permutation α) (a b c : α) (i : Fin 6) :
    relabel p (code a b c i) = code (p.forward a) (p.forward b) (p.forward c) i := by
  classical
  funext x
  change code a b c i (p.backward x) = _
  unfold code
  rw [show (p.backward x = a) = (x = p.forward a) from propext (backward_eq_iff p x a),
    show (p.backward x = b) = (x = p.forward b) from propext (backward_eq_iff p x b),
    show (p.backward x = c) = (x = p.forward c) from propext (backward_eq_iff p x c)]

def autoInverse (g : M.Automorphism) : M.Automorphism where
  toPermutation := g.toPermutation.symm
  edge_iff := by
    intro x y z
    have H := g.edge_iff (g.backward x) (g.backward y) (g.backward z)
    rw [g.rightInv,g.rightInv,g.rightInv] at H
    exact H.symm

theorem block_relabel (g : M.Automorphism) {a b c : α} (h : M.edge a b c) (i : Fin 6) :
    (pointPerm g.toPermutation).forward ((block M a b c h).point i) =
      (block M (g.forward a) (g.forward b) (g.forward c) ((g.edge_iff a b c).2 h)).point i :=
  Subtype.ext (relabel_code g.toPermutation a b c i)

theorem lift_relabel (g : M.Automorphism) (R : Fin 6 → Fin 6 → Fin 6 → Prop)
    {B : Pasch.Block (binarySystem α)} (hB : Blocks M B) {X Y Z : Point α}
    (h : B.Lift R X Y Z) :
    ∃ C, Blocks M C ∧ C.Lift R ((pointPerm g.toPermutation).forward X)
      ((pointPerm g.toPermutation).forward Y) ((pointPerm g.toPermutation).forward Z) := by
  obtain ⟨a,b,c,he,rfl⟩ := hB
  obtain ⟨i,j,k,hr,rfl,rfl,rfl⟩ := h
  let e := (g.edge_iff a b c).2 he
  exact ⟨block M (g.forward a) (g.forward b) (g.forward c) e,
    ⟨_,_,_,e,rfl⟩,i,j,k,hr,(block_relabel M g he i).symm,
      (block_relabel M g he j).symm,(block_relabel M g he k).symm⟩

theorem binary_edge_forward (p : Permutation α) {X Y Z : Point α}
    (h : (binarySystem α).edge X Y Z) :
    (binarySystem α).edge ((pointPerm p).forward X) ((pointPerm p).forward Y) ((pointPerm p).forward Z) := by
  refine ⟨fun he => h.1 ((pointPerm p).forward_injective he), ?_⟩
  exact congrArg (relabel p) h.2

theorem completion_edge_forward (g : M.Automorphism) {X Y Z : Point α}
    (h : (completion M).edge X Y Z) :
    (completion M).edge ((pointPerm g.toPermutation).forward X)
      ((pointPerm g.toPermutation).forward Y) ((pointPerm g.toPermutation).forward Z) := by
  rcases h with ⟨he,hr⟩ | ⟨B,hB,hB'⟩
  · refine Or.inl ⟨binary_edge_forward g.toPermutation he, ?_⟩
    rintro ⟨B,hB,hB'⟩
    obtain ⟨C,hC,hC'⟩ := lift_relabel M (autoInverse M g) Pasch.old hB hB'
    have hX : (pointPerm (autoInverse M g).toPermutation).forward ((pointPerm g.toPermutation).forward X) = X :=
      (pointPerm g.toPermutation).leftInv X
    have hY : (pointPerm (autoInverse M g).toPermutation).forward ((pointPerm g.toPermutation).forward Y) = Y :=
      (pointPerm g.toPermutation).leftInv Y
    have hZ : (pointPerm (autoInverse M g).toPermutation).forward ((pointPerm g.toPermutation).forward Z) = Z :=
      (pointPerm g.toPermutation).leftInv Z
    rw [hX,hY,hZ] at hC'
    exact hr ⟨C,hC,hC'⟩
  · exact Or.inr (lift_relabel M g Pasch.new hB hB')

/-- The extension of a given automorphism is just the coordinate
permutation; equivariance follows because it permutes the trades. -/
noncomputable def extend (g : M.Automorphism) : (completion M).Automorphism where
  toPermutation := pointPerm g.toPermutation
  edge_iff := by
    intro X Y Z
    constructor
    · intro h
      have H := completion_edge_forward M (autoInverse M g) h
      exact (by
        change (completion M).edge
          ((pointPerm g.toPermutation).backward ((pointPerm g.toPermutation).forward X))
          ((pointPerm g.toPermutation).backward ((pointPerm g.toPermutation).forward Y))
          ((pointPerm g.toPermutation).backward ((pointPerm g.toPermutation).forward Z)) at H
        rwa [(pointPerm g.toPermutation).leftInv,(pointPerm g.toPermutation).leftInv,
          (pointPerm g.toPermutation).leftInv] at H)
    · exact completion_edge_forward M g

theorem extend_on (g : M.Automorphism) (x : α) :
    (extend M g).forward (unit x) = unit (g.forward x) := pointPerm_unit g.toPermutation x

theorem extend_comp (g h : M.Automorphism) : extend M (h.comp g) = (extend M h).comp (extend M g) := by
  apply System.Automorphism.ext
  intro X
  apply Subtype.ext
  rfl

noncomputable def pointEnum (ground : List α) : List (Point α) := by
  classical
  exact (FiniteSets.enumBool ground).filterMap (fun v =>
    if h : v ≠ zero then some ⟨v,h⟩ else none)

theorem pointEnum_complete (ground : List α) (hAll : ∀ x, x ∈ ground) (v : Point α) :
    v ∈ pointEnum ground := by
  classical
  unfold pointEnum
  apply List.mem_filterMap.mpr
  refine ⟨v.val,FiniteSets.enumBool_complete ground hAll v.val,?_⟩
  simp [v.property]

/-- Cameron's induced equivariant completion, constructed and checked
without any external completion hypothesis. -/
theorem equivariant_completion {β : Type} (N : System β)
    (hfin : ∃ L : List β, ∀ b, b ∈ L) : N.HasEquivariantCompletion := by
  obtain ⟨L,hAll⟩ := hfin
  exact ⟨Point β,completion N,unit,extend N,⟨pointEnum L,pointEnum_complete L hAll⟩,
    completion_complete N,unit_injective,completion_induced N,extend_on N,extend_comp N⟩

theorem complete_coherent_eppa (ground : List α) (hAll : ∀ x, x ∈ ground) (hM : M.Complete) :
    M.CompleteCoherentEPPA :=
  M.complete_coherent_eppa_of_completion ground hAll hM (fun _ N hfin => equivariant_completion N hfin)


end SteinerEPPA.Cameron
