import SteinerEPPA.TaggedProduct

namespace SteinerEPPA.Pasch

variable {β : Type u} (N : System β)

/-- A finite index triple in any order can be lifted from one oriented edge. -/
theorem triple_edge (f : Fin 6 → β) {a b c i j k : Fin 6}
    (h : triple a b c i j k) (he : N.edge (f a) (f b) (f c)) :
    N.edge (f i) (f j) (f k) := by
  obtain ⟨hd,hi,hj,hk⟩ := h
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
    rcases hk with rfl | rfl | rfl
  all_goals
    first
    | exact False.elim (hd.1 rfl)
    | exact False.elim (hd.2.1 rfl)
    | exact False.elim (hd.2.2 rfl)
    | exact he
    | exact N.swap he
    | exact N.rotate he
    | exact N.rotate (N.rotate he)
    | exact N.reverse he
    | exact N.swap (N.rotate he)

theorem six_cases : ∀ i : Fin 6, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by decide

theorem old_has_sum : ∀ i j k : Fin 6, old i j k →
    3 ≤ i.val ∨ 3 ≤ j.val ∨ 3 ≤ k.val := by decide

theorem new_all_original : ∀ i j k : Fin 6, new i j k →
    i.val < 3 → j.val < 3 → k.val < 3 → triple 0 1 2 i j k := by decide

end SteinerEPPA.Pasch

namespace SteinerEPPA.TaggedProduct.Data

open Cameron

variable {α : Type u} {γ : Type v} {M : System α} (D : Data M γ)

theorem tag_reverse {a b c : α} (h : M.edge a b c) :
    D.tag a b c = D.tag a c b := (D.tag_swap h).trans (D.tag_rotate (M.swap h))

/-- The six Pasch points in the interchanged product. -/
def blockPoint {a b c : α} (h : M.edge a b c) (i : Fin 6) : Point γ × Point γ :=
  if i = 0 then D.represented a
  else if i = 1 then D.represented b
  else if i = 2 then D.represented c
  else if i = 3 then D.sumTagged a b (M.distinct h).1 (D.tag a b c)
  else if i = 4 then D.sumTagged a c (M.distinct h).2.2.symm (D.tag a b c)
  else D.sumTagged b c (M.distinct h).2.1 (D.tag a b c)

theorem blockPoint_head {a b c : α} (h : M.edge a b c) (i : Fin 6) :
    (D.blockPoint h i).1.val D.head = decide (i.val < 3) := by
  rcases Pasch.six_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [blockPoint,represented,sumTagged,D.embed_head,D.sum_head] <;> decide

theorem blockPoint_second {a b c : α} (h : M.edge a b c) (i : Fin 6) :
    (D.blockPoint h i).2 = if i.val < 3 then D.o else D.tag a b c := by
  rcases Pasch.six_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [blockPoint,represented,sumTagged,show ¬ (3 : Fin 6).val < 3 by decide,
      show ¬ (4 : Fin 6).val < 3 by decide,show ¬ (5 : Fin 6).val < 3 by decide]

theorem blockPoint_input {a b c : α} (h : M.edge a b c) (i : Fin 6) (x : α)
    (hi : i.val < 3) (he : D.blockPoint h i = D.represented x) :
    x = a ∨ x = b ∨ x = c := by
  rcases Pasch.six_cases i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (D.represented_injective (by simpa [blockPoint] using he.symm))
  · exact Or.inr (Or.inl (D.represented_injective (by simpa [blockPoint] using he.symm)))
  · exact Or.inr (Or.inr (D.represented_injective (by simpa [blockPoint] using he.symm)))
  all_goals omega

theorem blockPoint_injective {a b c : α} (h : M.edge a b c) :
    Function.Injective (D.blockPoint h) := by
  obtain ⟨hab,hbc,hca⟩ := M.distinct h
  have H1 : D.embed a ≠ D.embed b := fun he => hab (D.embed_inj he)
  have H2 : D.embed a ≠ D.embed c := fun he => hca (D.embed_inj he).symm
  have H3 : D.embed b ≠ D.embed c := fun he => hbc (D.embed_inj he)
  have H4 : D.sum a b hab ≠ D.sum a c hca.symm :=
    fun he => H3 (sumPoint_left_injective (D.embed a) (D.embed b) (D.embed c) H1 H2 he)
  have H5 : D.sum a b hab ≠ D.sum b c hbc := by
    intro he
    rw [D.sum_comm a b hab] at he
    exact H2 (sumPoint_left_injective (D.embed b) (D.embed a) (D.embed c) H1.symm H3 he)
  have H6 : D.sum a c hca.symm ≠ D.sum b c hbc := by
    intro he
    rw [D.sum_comm a c hca.symm,D.sum_comm b c hbc] at he
    exact H1 (sumPoint_left_injective (D.embed c) (D.embed a) (D.embed b) H2.symm H3.symm he)
  intro i j he
  have hfirst := congrArg Prod.fst he
  rcases Pasch.six_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases Pasch.six_cases j with rfl | rfl | rfl | rfl | rfl | rfl <;>
    try rfl <;> try (exfalso; contradiction)
  all_goals
    simp [blockPoint,represented,sumTagged] at hfirst
    first | exact False.elim (D.sum_ne_embed _ _ _ _ hfirst) |
      exact False.elim (D.sum_ne_embed _ _ _ _ hfirst.symm) | exact False.elim (H1 hfirst) | exact False.elim (H1 hfirst.symm) |
      exact False.elim (H2 hfirst) | exact False.elim (H2 hfirst.symm) |
      exact False.elim (H3 hfirst) | exact False.elim (H3 hfirst.symm) |
      exact False.elim (H4 hfirst) | exact False.elim (H4 hfirst.symm) |
      exact False.elim (H5 hfirst) | exact False.elim (H5 hfirst.symm) |
      exact False.elim (H6 hfirst) | exact False.elim (H6 hfirst.symm)

/-- Each input edge now has an actual Pasch trade with all four old
triples present in the interchanged product. -/
noncomputable def block {a b c : α} (h : M.edge a b c) : Pasch.Block D.interchanged where
  point := D.blockPoint h
  injective := D.blockPoint_injective h
  old_edge := by
    intro i j k he
    rcases he with he | he | he | he
    · apply Pasch.triple_edge _ _ he
      simpa [blockPoint] using D.outer_edge h
    · apply Pasch.triple_edge _ _ he
      have H := D.outer_edge (M.reverse h)
      rw [← D.tag_reverse h] at H
      simpa [blockPoint] using H
    · apply Pasch.triple_edge _ _ he
      have H := D.outer_edge (M.rotate h)
      rw [← D.tag_rotate h] at H
      simpa [blockPoint] using H
    · apply Pasch.triple_edge _ _ he
      simpa [blockPoint] using D.inner_edge h

def Blocks : Subset (Pasch.Block D.interchanged) :=
  fun B => ∃ a b c, ∃ h : M.edge a b c, B = D.block h

theorem block_swap_point {a b c : α} (h : M.edge a b c) (i : Fin 6) :
    (D.block h).point (swapIndex i) = (D.block (M.swap h)).point i := by
  have ht := D.tag_swap h
  rcases Pasch.six_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [block,blockPoint,swapIndex,sumTagged,← ht]
  exact D.sum_comm a b (M.distinct h).1

theorem block_rotate_point {a b c : α} (h : M.edge a b c) (i : Fin 6) :
    (D.block h).point (rotateIndex i) = (D.block (M.rotate h)).point i := by
  have ht := D.tag_rotate h
  rcases Pasch.six_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [block,blockPoint,rotateIndex,sumTagged,← ht]
  · exact D.sum_comm a b (M.distinct h).1
  · exact D.sum_comm a c (M.distinct h).2.2.symm

theorem new_swap_back {a b c : α} (h : M.edge a b c) {X Y Z : Point γ × Point γ} :
    (D.block (M.swap h)).Lift Pasch.new X Y Z → (D.block h).Lift Pasch.new X Y Z := by
  rintro ⟨i,j,k,he,hi,hj,hk⟩
  exact ⟨swapIndex i,swapIndex j,swapIndex k,swap_new i j k he,
    (D.block_swap_point h i).trans hi,(D.block_swap_point h j).trans hj,(D.block_swap_point h k).trans hk⟩

theorem new_rotate_back {a b c : α} (h : M.edge a b c) {X Y Z : Point γ × Point γ} :
    (D.block (M.rotate h)).Lift Pasch.new X Y Z → (D.block h).Lift Pasch.new X Y Z := by
  rintro ⟨i,j,k,he,hi,hj,hk⟩
  exact ⟨rotateIndex i,rotateIndex j,rotateIndex k,rotate_new i j k he,
    (D.block_rotate_point h i).trans hi,(D.block_rotate_point h j).trans hj,(D.block_rotate_point h k).trans hk⟩

theorem new_swap_iff {a b c : α} (h : M.edge a b c) (X Y Z : Point γ × Point γ) :
    (D.block h).Lift Pasch.new X Y Z ↔ (D.block (M.swap h)).Lift Pasch.new X Y Z :=
  ⟨D.new_swap_back (M.swap h),D.new_swap_back h⟩

theorem new_rotate_iff {a b c : α} (h : M.edge a b c) (X Y Z : Point γ × Point γ) :
    (D.block h).Lift Pasch.new X Y Z ↔ (D.block (M.rotate h)).Lift Pasch.new X Y Z :=
  ⟨fun H => D.new_rotate_back (M.rotate h) (D.new_rotate_back (M.rotate (M.rotate h)) H),
    D.new_rotate_back h⟩

theorem reorient {a b c x y : α} (h : M.edge a b c)
    (hx : x = a ∨ x = b ∨ x = c) (hy : y = a ∨ y = b ∨ y = c) (hxy : x ≠ y) :
    ∃ (z : α) (hz : M.edge x y z), ∀ X Y Z,
      (D.block h).Lift Pasch.new X Y Z ↔ (D.block hz).Lift Pasch.new X Y Z := by
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  · exact False.elim (hxy rfl)
  · exact ⟨c,h,fun _ _ _ => Iff.rfl⟩
  · exact ⟨b,M.reverse h,fun X Y Z => (D.new_swap_iff h X Y Z).trans (D.new_rotate_iff (M.swap h) X Y Z)⟩
  · exact ⟨c,M.swap h,D.new_swap_iff h⟩
  · exact False.elim (hxy rfl)
  · exact ⟨a,M.rotate h,D.new_rotate_iff h⟩
  · exact ⟨b,M.rotate (M.rotate h),fun X Y Z => (D.new_rotate_iff h X Y Z).trans (D.new_rotate_iff (M.rotate h) X Y Z)⟩
  · exact ⟨a,M.swap (M.rotate h),fun X Y Z => (D.new_rotate_iff h X Y Z).trans (D.new_swap_iff (M.rotate h) X Y Z)⟩
  · exact False.elim (hxy rfl)

/-- A shared sum point already identifies the unordered input triple,
because its second coordinate is its unique tag. -/
theorem common_sum_tag {a b c x y z : α} (h : M.edge a b c) (h' : M.edge x y z)
    (i j : Fin 6) (hi : 3 ≤ i.val) (he : D.blockPoint h i = D.blockPoint h' j) :
    D.tag a b c = D.tag x y z := by
  have H := congrArg (fun p : Point γ × Point γ => p.1.val D.head) he
  rw [D.blockPoint_head h i,D.blockPoint_head h' j] at H
  have hj : 3 ≤ j.val := by
    by_cases hj : j.val < 3
    · simp [show ¬ i.val < 3 by omega,hj] at H
    · omega
  have H' := congrArg Prod.snd he
  rw [D.blockPoint_second h i,D.blockPoint_second h' j,
    ite_eq_right (by omega),ite_eq_right (by omega)] at H'
  exact H'

theorem shared_old_tag {a b c x y z : α} (h : M.edge a b c) (h' : M.edge x y z)
    {X Y Z : Point γ × Point γ}
    (H : (D.block h).Lift Pasch.old X Y Z) (H' : (D.block h').Lift Pasch.old X Y Z) :
    D.tag a b c = D.tag x y z := by
  obtain ⟨i,j,k,hi,ha,hb,hc⟩ := H
  obtain ⟨i',j',k',hi',ha',hb',hc'⟩ := H'
  rcases Pasch.old_has_sum i j k hi with H | H | H
  · exact D.common_sum_tag h h' i i' H (ha.trans ha'.symm)
  · exact D.common_sum_tag h h' j j' H (hb.trans hb'.symm)
  · exact D.common_sum_tag h h' k k' H (hc.trans hc'.symm)

/-- The trades are compatible, including the case of different triples
with coincident sums: equality of a sum point also forces equal tags. -/
theorem blocks_compatible : Pasch.Compatible D.interchanged D.Blocks := by
  rintro B C ⟨a,b,c,h,rfl⟩ ⟨x,y,z,h',rfl⟩ X Y Z W H H'
  obtain ⟨U,hu⟩ := ((D.block h).lift_pair_coverage X Y).2 ⟨Z,H⟩
  obtain ⟨V,hv⟩ := ((D.block h').lift_pair_coverage X Y).2 ⟨W,H'⟩
  have huv := D.interchanged.unique ((D.block h).lift_old_edge hu) ((D.block h').lift_old_edge hv)
  subst V
  have ht := D.shared_old_tag h h' hu hv
  have hx := (D.tag_identifies h h' ht x).2 (Or.inl rfl)
  have hy := (D.tag_identifies h h' ht y).2 (Or.inr (Or.inl rfl))
  obtain ⟨z',hz',Hr⟩ := D.reorient h hx hy (M.distinct h').1
  have hz := M.unique hz' h'
  subst z'
  exact (D.block h').lift_new_unique ((Hr X Y Z).1 H) H'

noncomputable def completed : System (Point γ × Point γ) :=
  Pasch.switch D.interchanged D.Blocks D.blocks_compatible

theorem completed_complete : D.completed.Complete :=
  Pasch.switch_complete _ _ _ D.interchanged_complete

/-- The switched product induces exactly the input system. -/
theorem completed_induced (a b c : α) :
    D.completed.edge (D.represented a) (D.represented b) (D.represented c) ↔ M.edge a b c := by
  constructor
  · rintro (⟨he,_⟩ | ⟨B,hB,he⟩)
    · exact False.elim (D.no_represented_edge a b c he)
    · obtain ⟨x,y,z,h,rfl⟩ := hB
      obtain ⟨i,j,k,hn,hi,hj,hk⟩ := he
      have hlt (l : Fin 6) (w : α) (he : D.blockPoint h l = D.represented w) : l.val < 3 := by
        have H := D.blockPoint_head h l
        rw [he] at H
        change (D.embed w).val D.head = _ at H
        rw [D.embed_head] at H
        exact of_decide_eq_true H.symm
      have ha := D.blockPoint_input h i a (hlt i a hi) hi
      have hb := D.blockPoint_input h j b (hlt j b hj) hj
      have hc := D.blockPoint_input h k c (hlt k c hk) hk
      obtain ⟨hab,hbc,hca⟩ := (D.completed.distinct (Or.inr ⟨D.block h,⟨x,y,z,h,rfl⟩,i,j,k,hn,hi,hj,hk⟩))
      have hab' : a ≠ b := fun he => hab (congrArg D.represented he)
      have hbc' : b ≠ c := fun he => hbc (congrArg D.represented he)
      have hca' : c ≠ a := fun he => hca (congrArg D.represented he)
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        rcases hc with rfl | rfl | rfl <;> try contradiction
      all_goals first | exact h | exact M.swap h | exact M.rotate h |
        exact M.rotate (M.rotate h) | exact M.reverse h | exact M.swap (M.rotate h)
  · intro h
    refine Or.inr ⟨D.block h,⟨a,b,c,h,rfl⟩,0,1,2,by decide,?_ ,?_ ,?_⟩ <;> simp [block,blockPoint]

end SteinerEPPA.TaggedProduct.Data
