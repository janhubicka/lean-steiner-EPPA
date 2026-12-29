import SteinerEPPA.Cameron

namespace SteinerEPPA.System

variable {α : Type u} (M : System α)

/-- Choose the unique third point where a pair belongs to a triple. -/
noncomputable def third (x y : α) : α := by
  classical
  exact if h : ∃ z, M.edge x y z then Classical.choose h else y

theorem third_edge (x y : α) (h : ∃ z, M.edge x y z) : M.edge x y (M.third x y) := by
  classical
  unfold third
  rw [dite_eq_left h]
  exact Classical.choose_spec h

/-- In a complete system, a proper closed extension has at least twice as
many vertices, plus one. This is the size-gap lemma used in Section 3. -/
theorem closed_growth (ground : List α) (hn : ground.Nodup) (hAll : ∀ a, a ∈ ground)
    (hM : M.Complete) (D E : M.ClosedCode) (hDE : M.closedContains D E = true)
    (hne : D ≠ E) :
    2 * M.closedRank ground D + 1 ≤ M.closedRank ground E := by
  classical
  have hex : ∃ x, E.val x = true ∧ D.val x = false := by
    apply Classical.byContradiction
    intro h
    apply hne
    apply Subtype.ext
    funext x
    cases hd : D.val x <;> cases he : E.val x
    · rfl
    · exact False.elim (h ⟨x,he,hd⟩)
    · have H := (M.closedContains_iff D E).1 hDE x hd
      exact False.elim (Bool.noConfusion (he.symm.trans H))
    · rfl
  obtain ⟨x,hxE,hxD⟩ := hex
  let L := ground.filter D.val
  let K := L.map (M.third x)
  have hL : L.Nodup := List.Pairwise.filter _ hn
  have hLD (y : α) (hy : y ∈ L) : D.val y = true := (List.mem_filter.mp hy).2
  have hthird (y : α) (hy : y ∈ L) : M.edge x y (M.third x y) :=
    M.third_edge x y (hM x y (fun he => by
      have hh := hLD y hy
      rw [← he,hxD] at hh
      contradiction))
  have hK : K.Nodup := Matching.nodup_map_on L _ hL (fun y hy z hz he => by
    have H := M.reverse (hthird y hy)
    rw [he] at H
    exact M.unique H (M.reverse (hthird z hz)))
  have hKD (y : α) (hy : y ∈ K) : D.val y = false := by
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
    cases hd : D.val (M.third x z)
    · rfl
    · have hh := D.property (M.rotate (hthird z hz)) (hLD z hz) hd
      change D.val x = true at hh
      rw [hxD] at hh
      contradiction
  have hxK : x ∉ K := by
    intro hx
    obtain ⟨y,hy,he⟩ := List.mem_map.mp hx
    exact (M.distinct (hthird y hy)).2.2 he
  have hLK : (L ++ x :: K).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨hL,List.nodup_cons.mpr ⟨hxK,hK⟩,?_⟩
    intro y hy z hz he
    subst z
    rcases List.mem_cons.mp hz with rfl | hz
    · have hh := hLD y hy
      rw [hxD] at hh
      contradiction
    · have hh := hLD y hy
      rw [hKD y hz] at hh
      contradiction
  have hsub : L ++ x :: K ⊆ ground.filter E.val := by
    intro y hy
    apply List.mem_filter.mpr
    refine ⟨hAll y,?_⟩
    rcases List.mem_append.mp hy with hy | hy
    · exact (M.closedContains_iff D E).1 hDE y (hLD y hy)
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact hxE
      · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
        exact E.property (hthird z hz) hxE ((M.closedContains_iff D E).1 hDE z (hLD z hz))
  have hlen := hLK.length_le_of_subset hsub
  change (L ++ x :: L.map (M.third x)).length ≤ _ at hlen
  rw [List.length_append,List.length_cons,List.length_map,← List.countP_eq_length_filter] at hlen
  rw [← List.countP_eq_length_filter] at hlen
  unfold closedRank
  omega

end SteinerEPPA.System
