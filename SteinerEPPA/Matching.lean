import SteinerEPPA.Uniform

namespace SteinerEPPA
namespace Matching

variable {α : Type u}

/-- The number of an element in a finite enumerating list. -/
noncomputable def number (L : List α) (x : α) (hx : x ∈ L) : Fin L.length :=
  Classical.choose (List.mem_iff_get.mp hx)

theorem number_spec (L : List α) (x : α) (hx : x ∈ L) : L.get (number L x hx) = x :=
  Classical.choose_spec (List.mem_iff_get.mp hx)

theorem get_injective (L : List α) (hn : L.Nodup) : Function.Injective L.get := by
  intro i j h
  apply Fin.ext
  exact hn.eq_of_getElem_eq i.isLt j.isLt h

theorem number_get (L : List α) (hn : L.Nodup) (i : Fin L.length) :
    number L (L.get i) (List.get_mem L i) = i :=
  get_injective L hn (number_spec L _ _)

/-- Match two equal-length ordered lists using their fixed numbers. -/
noncomputable def matchAt (L K : List α) (h : L.length = K.length) (x : α) (hx : x ∈ L) : α :=
  K.get (Fin.cast h (number L x hx))

theorem matchAt_mem (L K : List α) (h : L.length = K.length) (x : α) (hx : x ∈ L) :
    matchAt L K h x hx ∈ K := List.get_mem K _

theorem matchAt_comp (L K N : List α) (hn : K.Nodup)
    (hLK : L.length = K.length) (hKN : K.length = N.length) (x : α) (hx : x ∈ L) :
    matchAt K N hKN (matchAt L K hLK x hx) (matchAt_mem L K hLK x hx) =
      matchAt L N (hLK.trans hKN) x hx := by
  unfold matchAt
  rw [number_get K hn]
  rfl

theorem matchAt_inverse (L K : List α) (hn : K.Nodup)
    (h : L.length = K.length) (x : α) (hx : x ∈ L) :
    matchAt K L h.symm (matchAt L K h x hx) (matchAt_mem L K h x hx) = x := by
  rw [matchAt_comp L K L hn h h.symm]
  exact number_spec L x hx

/-- A partial permutation with maps defined on the underlying type, restricted
by P and Q. The values of the maps outside their domains are immaterial. -/
structure PartialMap (P Q : α → Bool) where
  forward : α → α
  backward : α → α
  maps : ∀ i, P i = true → Q (forward i) = true
  mapsBack : ∀ i, Q i = true → P (backward i) = true
  leftInv : ∀ i, P i = true → backward (forward i) = i
  rightInv : ∀ i, Q i = true → forward (backward i) = i

namespace PartialMap

variable {P Q R : α → Bool}

def symm (p : PartialMap P Q) : PartialMap Q P :=
  ⟨p.backward, p.forward, p.mapsBack, p.maps, p.rightInv, p.leftInv⟩

def comp (q : PartialMap Q R) (p : PartialMap P Q) : PartialMap P R where
  forward := fun i => q.forward (p.forward i)
  backward := fun i => p.backward (q.backward i)
  maps := fun i h => q.maps _ (p.maps i h)
  mapsBack := fun i h => p.mapsBack _ (q.mapsBack i h)
  leftInv := fun i h => by rw [q.leftInv _ (p.maps i h), p.leftInv i h]
  rightInv := fun i h => by rw [p.rightInv _ (q.mapsBack i h), q.rightInv i h]

/-- Extensionality of the two total representatives (not just the domain). -/
theorem ext (p q : PartialMap P Q) (hf : p.forward = q.forward)
    (hb : p.backward = q.backward) : p = q := by
  cases p; cases q; cases hf; cases hb; rfl

theorem injectiveOn (p : PartialMap P Q) (a b : α) (ha : P a = true) (hb : P b = true)
    (he : p.forward a = p.forward b) : a = b := by
  rw [← p.leftInv a ha, ← p.leftInv b hb, he]

end PartialMap

/-- An intrinsic bijection between the domain and range subtypes always
has a total representative in the native partial-map interface. Outside
the respective domains the total functions are the identity. -/
def PartialMap.ofSubtype {P Q : α → Bool}
    (f : {i // P i = true} → {i // Q i = true})
    (g : {i // Q i = true} → {i // P i = true})
    (hl : ∀ i, g (f i) = i) (hr : ∀ i, f (g i) = i) : PartialMap P Q where
  forward i := if h : P i = true then (f ⟨i,h⟩).val else i
  backward i := if h : Q i = true then (g ⟨i,h⟩).val else i
  maps i hi := by simp [hi,(f ⟨i,hi⟩).property]
  mapsBack i hi := by simp [hi,(g ⟨i,hi⟩).property]
  leftInv i hi := by simp [hi,(f ⟨i,hi⟩).property,hl]
  rightInv i hi := by simp [hi,(g ⟨i,hi⟩).property,hr]

theorem PartialMap.ofSubtype_on {P Q : α → Bool}
    (f : {i // P i = true} → {i // Q i = true})
    (g : {i // Q i = true} → {i // P i = true})
    (hl : ∀ i, g (f i) = i) (hr : ∀ i, f (g i) = i) (i : α) (hi : P i = true) :
    (PartialMap.ofSubtype f g hl hr).forward i = (f ⟨i,hi⟩).val := by
  simp [PartialMap.ofSubtype,hi]

theorem nodup_map_on (L : List α) (f : α → α) (hn : L.Nodup)
    (h : ∀ a ∈ L, ∀ b ∈ L, f a = f b → a = b) : (L.map f).Nodup := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hn
    apply List.nodup_cons.mpr
    refine ⟨?_, ih hxs (fun a ha b hb => h a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))⟩
    intro hm
    obtain ⟨y, hy, he⟩ := List.mem_map.mp hm
    have H := h y (List.mem_cons_of_mem _ hy) x (List.mem_cons_self ..) he
    exact hx (H ▸ hy)

def outside (ground : List α) (P : α → Bool) : List α := ground.filter (fun i => !P i)

theorem outside_nodup (ground : List α) (hn : ground.Nodup) (P : α → Bool) : (outside ground P).Nodup :=
  List.Pairwise.filter _ hn

theorem mem_outside (ground : List α) (hAll : ∀ i, i ∈ ground) (P : α → Bool) (i : α) :
    i ∈ outside ground P ↔ P i = false := by
  simp [outside, List.mem_filter, hAll i]

/-- The ordered complements have equal lengths. -/
theorem outside_length (ground : List α) (hn : ground.Nodup) (hAll : ∀ i, i ∈ ground)
    {P Q : α → Bool} (p : PartialMap P Q) : (outside ground P).length = (outside ground Q).length := by
  have hnP : (ground.filter P).Nodup := List.Pairwise.filter _ hn
  have hnQ : (ground.filter Q).Nodup := List.Pairwise.filter _ hn
  have hnMap := nodup_map_on (ground.filter P) p.forward hnP
    (fun a ha b hb => p.injectiveOn a b (List.mem_filter.mp ha).2 (List.mem_filter.mp hb).2)
  have hp : ((ground.filter P).map p.forward).Perm (ground.filter Q) := by
    apply (List.perm_ext_iff_of_nodup hnMap hnQ).2
    intro a
    constructor
    · intro hm
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hm
      exact List.mem_filter.mpr ⟨hAll _, p.maps i (List.mem_filter.mp hi).2⟩
    · intro hm
      have ha := (List.mem_filter.mp hm).2
      exact List.mem_map.mpr ⟨p.backward a, List.mem_filter.mpr ⟨hAll _, p.mapsBack a ha⟩, p.rightInv _ ha⟩
  have hp' := hp.length_eq
  rw [List.length_map] at hp'
  have hnP' := List.length_eq_countP_add_countP P (l := ground)
  have hnQ' := List.length_eq_countP_add_countP Q (l := ground)
  rw [List.countP_eq_length_filter, List.countP_eq_length_filter] at hnP' hnQ'
  change ground.length = (ground.filter P).length + (outside ground P).length at hnP'
  change ground.length = (ground.filter Q).length + (outside ground Q).length at hnQ'
  omega

/-- Extend on the complement by matching the fixed order numbers. -/
noncomputable def extendMap (ground : List α) (hn : ground.Nodup) (hAll : ∀ i, i ∈ ground)
    {P Q : α → Bool} (p : PartialMap P Q) (i : α) : α :=
  if h : P i = true then p.forward i else
    matchAt (outside ground P) (outside ground Q) (outside_length ground hn hAll p) i
      ((mem_outside ground hAll P i).2 (by cases hp : P i <;> simp_all))

theorem extendMap_on (ground : List α) (hn : ground.Nodup) (hAll : ∀ i, i ∈ ground)
    {P Q : α → Bool} (p : PartialMap P Q) (i : α) (hi : P i = true) :
    extendMap ground hn hAll p i = p.forward i := by simp [extendMap, hi]

theorem extendMap_off (ground : List α) (hn : ground.Nodup) (hAll : ∀ i, i ∈ ground)
    {P Q : α → Bool} (p : PartialMap P Q) (i : α) (hi : P i = false) :
    extendMap ground hn hAll p i = matchAt (outside ground P) (outside ground Q)
      (outside_length ground hn hAll p) i ((mem_outside ground hAll P i).2 hi) := by
  simp [extendMap, hi]

theorem extendMap_domain (ground : List α) (hn : ground.Nodup) (hAll : ∀ i, i ∈ ground)
    {P Q : α → Bool} (p : PartialMap P Q) (i : α) : Q (extendMap ground hn hAll p i) = P i := by
  cases hi : P i with
  | true => rw [extendMap_on ground hn hAll p i hi]; exact p.maps i hi
  | false =>
    rw [extendMap_off ground hn hAll p i hi]
    exact (mem_outside ground hAll Q _).1 (matchAt_mem _ _ _ _ _)

theorem extendMap_inverse (ground : List α) (hn : ground.Nodup) (hAll : ∀ i, i ∈ ground)
    {P Q : α → Bool} (p : PartialMap P Q) (i : α) :
    extendMap ground hn hAll p.symm (extendMap ground hn hAll p i) = i := by
  have hq := extendMap_domain ground hn hAll p i
  cases hi : P i with
  | true =>
    rw [hi] at hq
    rw [extendMap_on ground hn hAll p.symm _ hq, extendMap_on ground hn hAll p i hi]
    exact p.leftInv i hi
  | false =>
    rw [hi] at hq
    rw [extendMap_off ground hn hAll p.symm _ hq]
    generalize he : extendMap ground hn hAll p i = j at hq ⊢
    have hj := extendMap_off ground hn hAll p i hi
    rw [he] at hj
    clear he
    subst j
    exact matchAt_inverse _ _ (outside_nodup ground hn Q) _ _ _

noncomputable def extendPermutation (ground : List α) (hn : ground.Nodup) (hAll : ∀ i, i ∈ ground)
    {P Q : α → Bool} (p : PartialMap P Q) : Permutation α :=
  ⟨extendMap ground hn hAll p, extendMap ground hn hAll p.symm, extendMap_inverse ground hn hAll p,
    extendMap_inverse ground hn hAll p.symm⟩

/-- The fixed numbering gives a coherent choice of a full permutation. -/
theorem extendMap_comp (ground : List α) (hn : ground.Nodup) (hAll : ∀ i, i ∈ ground)
    {P Q R : α → Bool} (p : PartialMap P Q) (q : PartialMap Q R) (i : α) :
    extendMap ground hn hAll (q.comp p) i = extendMap ground hn hAll q (extendMap ground hn hAll p i) := by
  have hq := extendMap_domain ground hn hAll p i
  cases hi : P i with
  | true =>
    rw [hi] at hq
    rw [extendMap_on ground hn hAll (q.comp p) i hi,
      extendMap_on ground hn hAll q _ hq, extendMap_on ground hn hAll p i hi]
    rfl
  | false =>
    rw [hi] at hq
    rw [extendMap_off ground hn hAll (q.comp p) i hi, extendMap_off ground hn hAll q _ hq]
    generalize he : extendMap ground hn hAll p i = j at hq ⊢
    have hj := extendMap_off ground hn hAll p i hi
    rw [he] at hj
    clear he
    subst j
    exact (matchAt_comp _ _ _ (outside_nodup ground hn Q) _ _ _ _).symm

theorem extendPermutation_comp (ground : List α) (hn : ground.Nodup) (hAll : ∀ i, i ∈ ground)
    {P Q R : α → Bool} (p : PartialMap P Q) (q : PartialMap Q R) :
    extendPermutation ground hn hAll (q.comp p) =
      (extendPermutation ground hn hAll q).comp (extendPermutation ground hn hAll p) := by
  exact Permutation.ext _ _ (extendMap_comp ground hn hAll p q)

/-- The chosen permutation depends only on the map on its actual domain. -/
theorem extendPermutation_congr (ground : List α) (hn : ground.Nodup)
    (hAll : ∀ i, i ∈ ground) {P Q : α → Bool} (p q : PartialMap P Q)
    (h : ∀ i, P i = true → p.forward i = q.forward i) :
    extendPermutation ground hn hAll p = extendPermutation ground hn hAll q := by
  apply Permutation.ext
  intro i
  cases hi : P i with
  | true =>
    change extendMap ground hn hAll p i = extendMap ground hn hAll q i
    rw [extendMap_on ground hn hAll p i hi,extendMap_on ground hn hAll q i hi,h i hi]
  | false =>
    change extendMap ground hn hAll p i = extendMap ground hn hAll q i
    rw [extendMap_off ground hn hAll p i hi,extendMap_off ground hn hAll q i hi]


end Matching
end SteinerEPPA
