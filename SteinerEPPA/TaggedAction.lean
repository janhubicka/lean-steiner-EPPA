import SteinerEPPA.TaggedPasch

namespace SteinerEPPA.TaggedProduct.Data

open Cameron

variable {α : Type u} {γ : Type v} {M : System α} (D : Data M γ)

theorem member_of_three {a b c x y z w : Point γ}
    (hx : member a b c x) (hy : member a b c y) (hz : member a b c z)
    (hxy : x ≠ y) (hyz : y ≠ z) (hzx : z ≠ x)
    (hw : member a b c w) : member x y z w := by
  simp only [member] at *
  grind

/-- A projected triple can prescribe at most one tag for a given fibre. -/
theorem need_unique (a b c p t t' : Point γ)
    (h : D.Need a b c p t) (h' : D.Need a b c p t') : t = t' := by
  obtain ⟨x,y,z,he,hx,hy,hp,hs,rfl⟩ := h
  obtain ⟨u,v,w,he',hu,hv,_,_,rfl⟩ := h'
  have hxy : D.embed x ≠ D.embed y := fun heq => (M.distinct he).1 (D.embed_inj heq)
  have hyp : D.embed y ≠ p := fun heq => D.sum_ne_embed x y _ y (hs.trans heq.symm)
  have hpx : p ≠ D.embed x := fun heq => D.sum_ne_embed x y _ x (hs.trans heq)
  have hu' := member_of_three hx hy hp hxy hyp hpx hu
  have hv' := member_of_three hx hy hp hxy hyp hpx hv
  have huu : u=x ∨ u=y := by
    rcases hu' with H | H | H
    · exact Or.inl (D.embed_inj H)
    · exact Or.inr (D.embed_inj H)
    · exact False.elim (D.sum_ne_embed x y _ u (hs.trans H.symm))
  have hvv : v=x ∨ v=y := by
    rcases hv' with H | H | H
    · exact Or.inl (D.embed_inj H)
    · exact Or.inr (D.embed_inj H)
    · exact False.elim (D.sum_ne_embed x y _ v (hs.trans H.symm))
  rcases huu with rfl | rfl <;> rcases hvv with rfl | rfl
  · exact False.elim ((M.distinct he').1 rfl)
  · rw [M.unique he' he]
  · have H := M.unique (M.swap he') he
    rw [H]
    exact D.tag_swap he
  · exact False.elim ((M.distinct he').1 rfl)

/-- A compatible binary permutation lifting a specified automorphism of
the input system. -/
structure Action (g : M.Automorphism) where
  perm : Permutation (Point γ)
  binary_iff : ∀ a b c, (binarySystem γ).edge (perm.forward a) (perm.forward b) (perm.forward c) ↔
    (binarySystem γ).edge a b c
  embed_map : ∀ a, perm.forward (D.embed a) = D.embed (g.forward a)
  o_fixed : perm.forward D.o = D.o
  tag_map : ∀ {a b c}, M.edge a b c → perm.forward (D.tag a b c) = D.tag (g.forward a) (g.forward b) (g.forward c)

namespace Action

variable {D} {g : M.Automorphism} (L : D.Action g)

theorem sum_map (a b : α) (h : a ≠ b) :
    L.perm.forward (D.sum a b h) = D.sum (g.forward a) (g.forward b)
      (fun he => h (g.toPermutation.forward_injective he)) := by
  have H := (L.binary_iff (D.embed a) (D.embed b) (D.sum a b h)).2
    (sumPoint_edge _ _ (fun he => h (D.embed_inj he)))
  rw [L.embed_map,L.embed_map] at H
  exact (binarySystem γ).unique H (sumPoint_edge _ _ (fun he => h (g.toPermutation.forward_injective (D.embed_inj he))))

def symm : D.Action (Cameron.autoInverse M g) where
  perm := L.perm.symm
  binary_iff a b c := by
    have H := L.binary_iff (L.perm.backward a) (L.perm.backward b) (L.perm.backward c)
    rw [L.perm.rightInv,L.perm.rightInv,L.perm.rightInv] at H
    exact H.symm
  embed_map a := by
    apply L.perm.forward_injective
    change L.perm.forward (L.perm.backward (D.embed a)) = L.perm.forward (D.embed (g.backward a))
    rw [L.perm.rightInv,L.embed_map,g.rightInv]
  o_fixed := by
    apply L.perm.forward_injective
    change L.perm.forward (L.perm.backward D.o) = L.perm.forward D.o
    rw [L.perm.rightInv,L.o_fixed]
  tag_map := by
    intro a b c h
    apply L.perm.forward_injective
    change L.perm.forward (L.perm.backward (D.tag a b c)) =
      L.perm.forward (D.tag (g.backward a) (g.backward b) (g.backward c))
    have hb : M.edge (g.backward a) (g.backward b) (g.backward c) :=
      ((Cameron.autoInverse M g).edge_iff a b c).2 h
    rw [L.perm.rightInv,L.tag_map hb,g.rightInv,g.rightInv,g.rightInv]

theorem member_map (a b c p : Point γ) (h : member a b c p) :
    member (L.perm.forward a) (L.perm.forward b) (L.perm.forward c) (L.perm.forward p) := by
  rcases h with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

theorem need_map (a b c p t : Point γ) (h : D.Need a b c p t) :
    D.Need (L.perm.forward a) (L.perm.forward b) (L.perm.forward c) (L.perm.forward p) (L.perm.forward t) := by
  obtain ⟨x,y,z,he,hx,hy,hp,hs,ht⟩ := h
  refine ⟨g.forward x,g.forward y,g.forward z,(g.edge_iff x y z).2 he,?_,?_,L.member_map _ _ _ _ hp,?_,?_⟩
  · rw [← L.embed_map]; exact L.member_map _ _ _ _ hx
  · rw [← L.embed_map]; exact L.member_map _ _ _ _ hy
  · rw [← L.sum_map x y (M.distinct he).1,hs]
  · rw [ht,L.tag_map he]

theorem need_map_iff (a b c p t : Point γ) :
    D.Need (L.perm.forward a) (L.perm.forward b) (L.perm.forward c) (L.perm.forward p) (L.perm.forward t) ↔
    D.Need a b c p t := by
  constructor
  · intro h
    have H := L.symm.need_map _ _ _ _ _ h
    change D.Need (L.perm.backward (L.perm.forward a)) (L.perm.backward (L.perm.forward b))
      (L.perm.backward (L.perm.forward c)) (L.perm.backward (L.perm.forward p))
      (L.perm.backward (L.perm.forward t)) at H
    simpa only [L.perm.leftInv] using H
  · exact L.need_map a b c p t

theorem chooseTag_map (a b c p : Point γ) :
    D.chooseTag (D.Need (L.perm.forward a) (L.perm.forward b) (L.perm.forward c) (L.perm.forward p)) =
      L.perm.forward (D.chooseTag (D.Need a b c p)) := by
  classical
  by_cases h : ∃ t, D.Need a b c p t
  · obtain ⟨t,ht⟩ := h
    have H := L.need_map a b c p t ht
    rw [D.chooseTag_eq _ _ ht (fun s hs => D.need_unique _ _ _ _ _ _ hs ht),
        D.chooseTag_eq _ _ H (fun s hs => D.need_unique _ _ _ _ _ _ hs H)]
  · have H : ¬ ∃ t, D.Need (L.perm.forward a) (L.perm.forward b) (L.perm.forward c) (L.perm.forward p) t := by
      rintro ⟨t,ht⟩
      have H' := ht
      rw [← L.perm.rightInv t] at H'
      exact h ⟨L.perm.backward t,(L.need_map_iff _ _ _ _ _).1 H'⟩
    rw [D.chooseTag_none _ H,D.chooseTag_none _ h,L.o_fixed]

theorem twist_map (a b c p v : Point γ) :
    (D.twist.perm (L.perm.forward a) (L.perm.forward b) (L.perm.forward c) (L.perm.forward p)).forward
        (L.perm.forward v) = L.perm.forward ((D.twist.perm a b c p).forward v) := by
  change Permutation.exchangeFun D.o (D.chooseTag _) (L.perm.forward v) =
    L.perm.forward (Permutation.exchangeFun D.o (D.chooseTag _) v)
  rw [L.chooseTag_map,← L.o_fixed,Permutation.exchange_natural,L.o_fixed]

theorem full_iff (a b c : Point γ) :
    (binarySystem γ).FullTriple (L.perm.forward a) (L.perm.forward b) (L.perm.forward c) ↔
    (binarySystem γ).FullTriple a b c := by
  unfold System.FullTriple
  rw [L.binary_iff]
  constructor
  · rintro (⟨h₁,h₂⟩ | he)
    · exact Or.inl ⟨L.perm.forward_injective h₁,L.perm.forward_injective h₂⟩
    · exact Or.inr he
  · rintro (⟨rfl,rfl⟩ | he)
    · exact Or.inl ⟨rfl,rfl⟩
    · exact Or.inr he

def productPerm : Permutation (Point γ × Point γ) where
  forward x := (L.perm.forward x.1,L.perm.forward x.2)
  backward x := (L.perm.backward x.1,L.perm.backward x.2)
  leftInv x := Prod.ext (L.perm.leftInv x.1) (L.perm.leftInv x.2)
  rightInv x := Prod.ext (L.perm.rightInv x.1) (L.perm.rightInv x.2)

theorem interchanged_iff (x y z : Point γ × Point γ) :
    D.interchanged.edge (L.productPerm.forward x) (L.productPerm.forward y) (L.productPerm.forward z) ↔
    D.interchanged.edge x y z :=
  FibreProduct.map_edge _ _ D.twist L.full_iff L.full_iff L.twist_map x y z

theorem represented_map (a : α) :
    L.productPerm.forward (D.represented a) = D.represented (g.forward a) :=
  Prod.ext (L.embed_map a) L.o_fixed

theorem block_map {a b c : α} (h : M.edge a b c) (i : Fin 6) :
    L.productPerm.forward ((D.block h).point i) =
      (D.block ((g.edge_iff a b c).2 h)).point i := by
  rcases Pasch.six_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [block,blockPoint]
  · exact L.represented_map a
  · exact L.represented_map b
  · exact L.represented_map c
  · exact Prod.ext (L.sum_map a b (M.distinct h).1) (L.tag_map h)
  · exact Prod.ext (L.sum_map a c (M.distinct h).2.2.symm) (L.tag_map h)
  · exact Prod.ext (L.sum_map b c (M.distinct h).2.1) (L.tag_map h)

theorem lift_map (R : Fin 6 → Fin 6 → Fin 6 → Prop)
    {B : Pasch.Block D.interchanged} (hB : D.Blocks B) {X Y Z : Point γ × Point γ}
    (h : B.Lift R X Y Z) :
    ∃ C, D.Blocks C ∧ C.Lift R (L.productPerm.forward X) (L.productPerm.forward Y) (L.productPerm.forward Z) := by
  obtain ⟨a,b,c,he,rfl⟩ := hB
  obtain ⟨i,j,k,hr,rfl,rfl,rfl⟩ := h
  let e := (g.edge_iff a b c).2 he
  exact ⟨D.block e,⟨_,_,_,e,rfl⟩,i,j,k,hr,(L.block_map he i).symm,(L.block_map he j).symm,(L.block_map he k).symm⟩

theorem completed_forward {X Y Z : Point γ × Point γ} (h : D.completed.edge X Y Z) :
    D.completed.edge (L.productPerm.forward X) (L.productPerm.forward Y) (L.productPerm.forward Z) := by
  rcases h with ⟨he,hr⟩ | ⟨B,hB,hB'⟩
  · refine Or.inl ⟨(L.interchanged_iff X Y Z).2 he,?_⟩
    rintro ⟨B,hB,hB'⟩
    obtain ⟨C,hC,H⟩ := L.symm.lift_map Pasch.old hB hB'
    change C.Lift Pasch.old
      (L.productPerm.backward (L.productPerm.forward X))
      (L.productPerm.backward (L.productPerm.forward Y))
      (L.productPerm.backward (L.productPerm.forward Z)) at H
    rw [L.productPerm.leftInv,L.productPerm.leftInv,L.productPerm.leftInv] at H
    exact hr ⟨C,hC,H⟩
  · exact Or.inr (L.lift_map Pasch.new hB hB')

/-- The diagonal binary action respects both the interchanges and the
simultaneous Pasch switches. -/
noncomputable def completedAuto : D.completed.Automorphism where
  toPermutation := L.productPerm
  edge_iff := by
    intro X Y Z
    constructor
    · intro h
      have H := L.symm.completed_forward h
      change D.completed.edge (L.productPerm.backward (L.productPerm.forward X))
        (L.productPerm.backward (L.productPerm.forward Y))
        (L.productPerm.backward (L.productPerm.forward Z)) at H
      rwa [L.productPerm.leftInv,L.productPerm.leftInv,L.productPerm.leftInv] at H
    · exact L.completed_forward

theorem completedAuto_on (a : α) :
    L.completedAuto.forward (D.represented a) = D.represented (g.forward a) :=
  L.represented_map a

end Action
end SteinerEPPA.TaggedProduct.Data
