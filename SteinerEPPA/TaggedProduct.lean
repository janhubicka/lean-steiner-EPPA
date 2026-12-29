import SteinerEPPA.FibreProduct

namespace SteinerEPPA.Cameron

variable {γ : Type u}

/-- The sum of two different nonzero vectors is nonzero. -/
def sumPoint (a b : Point γ) (h : a ≠ b) : Point γ :=
  ⟨add a.val b.val,fun he => h (Subtype.ext ((add_eq_zero _ _).1 he))⟩

theorem sumPoint_comm (a b : Point γ) (h : a ≠ b) :
    sumPoint a b h = sumPoint b a h.symm :=
  Subtype.ext (add_comm _ _)

theorem sumPoint_left_injective (a b c : Point γ) (hb : a ≠ b) (hc : a ≠ c)
    (h : sumPoint a b hb = sumPoint a c hc) : b = c := by
  apply Subtype.ext
  have H := congrArg Subtype.val h
  change add a.val b.val = add a.val c.val at H
  have H' := congrArg (add a.val) H
  rwa [add_left_cancel,add_left_cancel] at H'

theorem sumPoint_head (a b : Point γ) (h : a ≠ b) (i : γ)
    (ha : a.val i = true) (hb : b.val i = true) :
    (sumPoint a b h).val i = false := by
  change (a.val i ^^ b.val i) = false
  rw [ha,hb]
  rfl

theorem sumPoint_edge (a b : Point γ) (h : a ≠ b) :
    (binarySystem γ).edge a b (sumPoint a b h) := ⟨h,rfl⟩

theorem sums_edge (a b c : Point γ) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    (binarySystem γ).edge (sumPoint a b hab) (sumPoint a c hca.symm) (sumPoint b c hbc) := by
  refine ⟨fun h => hbc (sumPoint_left_injective a b c hab hca.symm h),?_⟩
  funext i
  change ((a.val i ^^ b.val i) ^^ (a.val i ^^ c.val i)) = (b.val i ^^ c.val i)
  cases a.val i <;> cases b.val i <;> cases c.val i <;> rfl

end SteinerEPPA.Cameron

namespace SteinerEPPA.TaggedProduct

open Cameron

variable {α : Type u} {γ : Type v} (M : System α)

/-- The leading-one vertex codes and distinct equivariant triple tags used
by the smaller completion. Symmetry of a tag is required only on edges. -/
structure Data (γ : Type v) where
  head : γ
  embed : α → Point γ
  embed_inj : Function.Injective embed
  embed_head : ∀ a, (embed a).val head = true
  o : Point γ
  tag : α → α → α → Point γ
  tag_ne_o : ∀ {a b c}, M.edge a b c → tag a b c ≠ o
  tag_swap : ∀ {a b c}, M.edge a b c → tag a b c = tag b a c
  tag_rotate : ∀ {a b c}, M.edge a b c → tag a b c = tag b c a
  tag_identifies : ∀ {a b c x y z}, M.edge a b c → M.edge x y z →
    tag a b c = tag x y z → ∀ w, (w = a ∨ w = b ∨ w = c) ↔ (w = x ∨ w = y ∨ w = z)

namespace Data

variable {M} (D : Data M γ)

def sum (a b : α) (h : a ≠ b) : Point γ := sumPoint (D.embed a) (D.embed b) (fun he => h (D.embed_inj he))

theorem sum_comm (a b : α) (h : a ≠ b) : D.sum a b h = D.sum b a h.symm :=
  sumPoint_comm _ _ _

theorem sum_head (a b : α) (h : a ≠ b) : (D.sum a b h).val D.head = false :=
  sumPoint_head _ _ _ _ (D.embed_head a) (D.embed_head b)

theorem sum_ne_embed (a b : α) (h : a ≠ b) (x : α) : D.sum a b h ≠ D.embed x := by
  intro he
  have H := D.sum_head a b h
  rw [he,D.embed_head] at H
  contradiction

def member (a b c x : Point γ) : Prop := x = a ∨ x = b ∨ x = c

/-- A fibre is interchanged if it is the leading-zero sum coordinate of
a projection determined by two vertices of an input triple. -/
def Need (a b c p t : Point γ) : Prop :=
  ∃ x y z, ∃ h : M.edge x y z, member a b c (D.embed x) ∧ member a b c (D.embed y) ∧
    member a b c p ∧ D.sum x y (M.distinct h).1 = p ∧ t = D.tag x y z

theorem need_swap (a b c p : Point γ) : D.Need a b c p = D.Need b a c p := by
  funext t
  apply propext
  simp only [Need,member]
  grind

theorem need_rotate (a b c p : Point γ) : D.Need a b c p = D.Need b c a p := by
  funext t
  apply propext
  simp only [Need,member]
  grind

noncomputable def chooseTag (R : Point γ → Prop) : Point γ := by
  classical
  exact if h : ∃ t, R t then Classical.choose h else D.o

theorem chooseTag_none (R : Point γ → Prop) (h : ¬ ∃ t, R t) : D.chooseTag R = D.o := by
  classical
  simp [chooseTag,h]

theorem chooseTag_eq (R : Point γ → Prop) (t : Point γ) (h : R t)
    (hu : ∀ s, R s → s = t) : D.chooseTag R = t := by
  classical
  unfold chooseTag
  rw [dite_eq_left (show ∃ s, R s from ⟨t,h⟩)]
  exact hu _ (Classical.choose_spec (show ∃ s, R s from ⟨t,h⟩))

noncomputable def twist : FibreProduct.Twist (Point γ) (Point γ) where
  perm a b c p := Permutation.exchange D.o (D.chooseTag (D.Need a b c p))
  swap a b c p := by rw [D.need_swap a b c p]
  rotate a b c p := by rw [D.need_rotate a b c p]

noncomputable def interchanged : System (Point γ × Point γ) :=
  FibreProduct.system (binarySystem γ) (binarySystem γ) D.twist

theorem interchanged_complete : D.interchanged.Complete :=
  FibreProduct.interchanges_complete _ _ _ binary_complete binary_complete

/-- The projections whose first coordinates all have head zero are
untouched, as are all fibres of head one. -/
theorem need_head_false {a b c p t : Point γ} (h : D.Need a b c p t) :
    p.val D.head = false := by
  obtain ⟨x,y,z,he,_,_,_,hp,_⟩ := h
  rw [← hp,D.sum_head]

theorem twist_head_one (a b c p v : Point γ) (hp : p.val D.head = true) :
    (D.twist.perm a b c p).forward v = v := by
  change Permutation.exchangeFun D.o (D.chooseTag (D.Need a b c p)) v = v
  rw [D.chooseTag_none _ (by
    rintro ⟨t,h⟩
    have H := D.need_head_false h
    rw [hp] at H
    contradiction),Permutation.exchange_same]

theorem twist_all_zero (a b c p v : Point γ)
    (ha : a.val D.head = false) (hb : b.val D.head = false) (hc : c.val D.head = false) :
    (D.twist.perm a b c p).forward v = v := by
  change Permutation.exchangeFun D.o (D.chooseTag (D.Need a b c p)) v = v
  rw [D.chooseTag_none _ (by
    rintro ⟨t,x,y,z,he,hx,_,_,_,_⟩
    rcases hx with hx | hx | hx <;>
      have H := D.embed_head x <;> rw [hx] at H
    · rw [ha] at H; contradiction
    · rw [hb] at H; contradiction
    · rw [hc] at H; contradiction),Permutation.exchange_same]

theorem need_outer_unique {x y z : α} (h : M.edge x y z) (t : Point γ)
    (ht : D.Need (D.embed x) (D.embed y) (D.sum x y (M.distinct h).1)
      (D.sum x y (M.distinct h).1) t) : t = D.tag x y z := by
  obtain ⟨u,v,w,he,hu,hv,_,_,rfl⟩ := ht
  have hu' : u = x ∨ u = y := by
    rcases hu with hu | hu | hu
    · exact Or.inl (D.embed_inj hu)
    · exact Or.inr (D.embed_inj hu)
    · exact False.elim (D.sum_ne_embed x y _ u hu.symm)
  have hv' : v = x ∨ v = y := by
    rcases hv with hv | hv | hv
    · exact Or.inl (D.embed_inj hv)
    · exact Or.inr (D.embed_inj hv)
    · exact False.elim (D.sum_ne_embed x y _ v hv.symm)
  rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl
  · exact False.elim ((M.distinct he).1 rfl)
  · rw [M.unique he h]
  · have H := M.unique (M.swap he) h
    rw [H]
    exact D.tag_swap (M.swap h)
  · exact False.elim ((M.distinct he).1 rfl)

/-- The three cross-fibre triples use precisely the tag of their input
edge, and hence the indicated transposition. -/
theorem twist_outer_tag {x y z : α} (h : M.edge x y z) (v : Point γ) :
    (D.twist.perm (D.embed x) (D.embed y) (D.sum x y (M.distinct h).1)
      (D.sum x y (M.distinct h).1)).forward v = Permutation.exchangeFun D.o (D.tag x y z) v := by
  have H : D.Need (D.embed x) (D.embed y) (D.sum x y (M.distinct h).1)
      (D.sum x y (M.distinct h).1) (D.tag x y z) :=
    ⟨x,y,z,h,Or.inl rfl,Or.inr (Or.inl rfl),Or.inr (Or.inr rfl),rfl,rfl⟩
  change Permutation.exchangeFun D.o (D.chooseTag _) v = _
  rw [D.chooseTag_eq _ _ H (fun t ht => D.need_outer_unique h t ht)]

def represented (a : α) : Point γ × Point γ := (D.embed a,D.o)

theorem represented_injective : Function.Injective D.represented :=
  fun _ _ h => D.embed_inj (congrArg Prod.fst h)

def sumTagged (a b : α) (h : a ≠ b) (t : Point γ) : Point γ × Point γ :=
  (D.sum a b h,t)

theorem outer_edge {a b c : α} (h : M.edge a b c) :
    D.interchanged.edge (D.represented a) (D.represented b)
      (D.sumTagged a b (M.distinct h).1 (D.tag a b c)) := by
  refine ⟨fun he => (M.distinct h).1 (D.represented_injective he),Or.inr
    (sumPoint_edge (D.embed a) (D.embed b) (fun he => (M.distinct h).1 (D.embed_inj he))),?_⟩
  change (binarySystem γ).FullTriple
    ((D.twist.perm (D.embed a) (D.embed b) (D.sum a b (M.distinct h).1) (D.embed a)).forward D.o)
    ((D.twist.perm (D.embed a) (D.embed b) (D.sum a b (M.distinct h).1) (D.embed b)).forward D.o)
    ((D.twist.perm (D.embed a) (D.embed b) (D.sum a b (M.distinct h).1) (D.sum a b (M.distinct h).1)).forward (D.tag a b c))
  rw [D.twist_head_one _ _ _ _ _ (D.embed_head a),D.twist_head_one _ _ _ _ _ (D.embed_head b),
    D.twist_outer_tag h,Permutation.exchange_right]
  exact System.full_refl _ _

theorem inner_edge {a b c : α} (h : M.edge a b c) :
    D.interchanged.edge
      (D.sumTagged a b (M.distinct h).1 (D.tag a b c))
      (D.sumTagged a c (M.distinct h).2.2.symm (D.tag a b c))
      (D.sumTagged b c (M.distinct h).2.1 (D.tag a b c)) := by
  have H := sums_edge (D.embed a) (D.embed b) (D.embed c)
    (fun he => (M.distinct h).1 (D.embed_inj he))
    (fun he => (M.distinct h).2.1 (D.embed_inj he))
    (fun he => (M.distinct h).2.2 (D.embed_inj he))
  refine ⟨fun he => H.1 (congrArg Prod.fst he),Or.inr H,?_⟩
  have hab := D.sum_head a b (M.distinct h).1
  have hac := D.sum_head a c (M.distinct h).2.2.symm
  have hbc := D.sum_head b c (M.distinct h).2.1
  change (binarySystem γ).FullTriple
    ((D.twist.perm _ _ _ (D.sum a b (M.distinct h).1)).forward (D.tag a b c))
    ((D.twist.perm _ _ _ (D.sum a c (M.distinct h).2.2.symm)).forward (D.tag a b c))
    ((D.twist.perm _ _ _ (D.sum b c (M.distinct h).2.1)).forward (D.tag a b c))
  simp only [sumTagged]
  rw [D.twist_all_zero _ _ _ _ _ hab hac hbc,D.twist_all_zero _ _ _ _ _ hab hac hbc,
    D.twist_all_zero _ _ _ _ _ hab hac hbc]
  exact System.full_refl _ _

/-- The interchanged product has no edge consisting of three represented
vertices before the Pasch switches. -/
theorem no_represented_edge (a b c : α) :
    ¬ D.interchanged.edge (D.represented a) (D.represented b) (D.represented c) := by
  rintro ⟨hne,hp,_⟩
  rcases hp with ⟨h₁,_⟩ | he
  · exact hne (Prod.ext h₁ rfl)
  · have H := congrFun he.2 D.head
    change ((D.embed a).val D.head ^^ (D.embed b).val D.head) = (D.embed c).val D.head at H
    rw [D.embed_head,D.embed_head,D.embed_head] at H
    contradiction

end Data
end SteinerEPPA.TaggedProduct
