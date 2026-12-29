import SteinerEPPA.AdmissibleOrders

/-! Cameron (2005), Lemma 3 and Theorem 2. The only external design
theory input is the Doyen--Wilson subsystem embedding theorem. -/
namespace SteinerEPPA.CameronOrders

open SteinerEPPA.System

/-- Doyen--Wilson, with the subsystem and its complement relabelled onto
disjoint finite sets. No automorphism extension is assumed here. -/
def DoyenWilson : Prop :=
  ∀ x q : Nat, Admissible x → Admissible (x+q) → x+1 ≤ q →
    ∃ Y : System (Fin x ⊕ Fin q), Y.Complete ∧
      Y.Closed (fun z => ∃ a : Fin x, z = Sum.inl a)

/-- Symmetric Latin relation of the cyclic group of order q. The sum of
three representatives is zero modulo q; using its three possible values
avoids any algebraic-library dependency. -/
def latin {q : Nat} (a b c : Fin q) : Prop :=
  a.val+b.val+c.val = 0 ∨ a.val+b.val+c.val = q ∨ a.val+b.val+c.val = 2*q

theorem latin_swap {q : Nat} {a b c : Fin q} (h : latin a b c) : latin b a c := by
  unfold latin at *
  omega

theorem latin_rotate {q : Nat} {a b c : Fin q} (h : latin a b c) : latin b c a := by
  unfold latin at *
  omega

theorem latin_unique {q : Nat} {a b c d : Fin q} (h : latin a b c) (h' : latin a b d) : c = d := by
  apply Fin.eq_of_val_eq
  have hc := c.isLt
  have hd := d.isLt
  unfold latin at *
  omega

theorem latin_complete {q : Nat} (a b : Fin q) : ∃ c : Fin q, latin a b c := by
  have ha := a.isLt
  have hb := b.isLt
  by_cases h : a.val+b.val = 0 ∨ a.val+b.val = q
  · exact ⟨⟨0,by omega⟩,by unfold latin; dsimp; omega⟩
  · by_cases h' : a.val+b.val < q
    · exact ⟨⟨q-(a.val+b.val),by omega⟩,by unfold latin; dsimp; omega⟩
    · exact ⟨⟨2*q-(a.val+b.val),by omega⟩,by unfold latin; dsimp; omega⟩

theorem latin_zero (q : Nat) (hq : 0 < q) :
    latin (⟨0,hq⟩ : Fin q) ⟨0,hq⟩ ⟨0,hq⟩ := Or.inl rfl

variable {α : Type} {x q : Nat} (V : System α) (Y : System (Fin x ⊕ Fin q))

abbrev Carrier (α : Type) (x q : Nat) := Fin x ⊕ (α × Fin q)

/-- Amalgamate copies of Y over their common closed subsystem X. Join
distinct fibres by the triples of V and the symmetric Latin relation. -/
def edge : Carrier α x q → Carrier α x q → Carrier α x q → Prop
  | .inl a, .inl b, .inl c => Y.edge (.inl a) (.inl b) (.inl c)
  | .inl a, .inr (p,b), .inr (r,c) => p = r ∧ Y.edge (.inl a) (.inr b) (.inr c)
  | .inr (p,a), .inl b, .inr (r,c) => p = r ∧ Y.edge (.inr a) (.inl b) (.inr c)
  | .inr (p,a), .inr (r,b), .inl c => p = r ∧ Y.edge (.inr a) (.inr b) (.inl c)
  | .inr (p,a), .inr (r,b), .inr (s,c) =>
      (p = r ∧ r = s ∧ Y.edge (.inr a) (.inr b) (.inr c)) ∨
      (V.edge p r s ∧ latin a b c)
  | _, _, _ => False

theorem edge_distinct {a b c : Carrier α x q} (h : edge V Y a b c) :
    a ≠ b ∧ b ≠ c ∧ c ≠ a := by
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      cases c with
      | inl c => simpa [edge] using Y.distinct h
      | inr c => exact False.elim h
    | inr b =>
      cases c with
      | inl c => exact False.elim h
      | inr c =>
        obtain ⟨_,he⟩ := h
        have hn := Y.distinct he
        simp only [ne_eq,Sum.inl_ne_inr,Sum.inr.injEq,Sum.inr_ne_inl,
          not_false_eq_true,true_and,and_true] at *
        grind
  | inr a =>
    rcases a with ⟨p,a⟩
    cases b with
    | inl b =>
      cases c with
      | inl c => exact False.elim h
      | inr c =>
        obtain ⟨_,he⟩ := h
        have hn := Y.distinct he
        simp at hn ⊢
        grind
    | inr b =>
      rcases b with ⟨r,b⟩
      cases c with
      | inl c =>
        obtain ⟨_,he⟩ := h
        have hn := Y.distinct he
        simp at hn ⊢
        grind
      | inr c =>
        rcases c with ⟨s,c⟩
        rcases h with ⟨_,_,he⟩ | ⟨he,_⟩
        · have hn := Y.distinct he
          simp at hn ⊢
          grind
        · have hn := V.distinct he
          simp at ⊢
          grind

theorem edge_swap {a b c : Carrier α x q} (h : edge V Y a b c) : edge V Y b a c := by
  cases a <;> cases b <;> cases c <;> simp only [edge] at h ⊢ <;>
    grind [System.swap,latin_swap]

theorem edge_rotate {a b c : Carrier α x q} (h : edge V Y a b c) : edge V Y b c a := by
  cases a <;> cases b <;> cases c <;> simp only [edge] at h ⊢ <;>
    grind [System.rotate,latin_rotate]

theorem edge_unique {a b c d : Carrier α x q} (h : edge V Y a b c) (h' : edge V Y a b d) : c = d := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp only [edge] at h h' <;>
    grind [System.unique,System.distinct,latin_unique]

def product : System (Carrier α x q) :=
  ⟨edge V Y,edge_distinct V Y,edge_swap V Y,edge_rotate V Y,edge_unique V Y⟩


theorem no_two_shared (hX : Y.Closed (fun z => ∃ a : Fin x, z = Sum.inl a))
    (a b : Fin x) (c : Fin q) : ¬ Y.edge (.inl a) (.inl b) (.inr c) := by
  intro he
  obtain ⟨d,hd⟩ := hX he ⟨a,rfl⟩ ⟨b,rfl⟩
  contradiction

theorem product_complete (hV : V.Complete) (hY : Y.Complete)
    (hX : Y.Closed (fun z => ∃ a : Fin x, z = Sum.inl a)) :
    (product V Y).Complete := by
  intro a b hab
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      obtain ⟨c,hc⟩ := hY (.inl a) (.inl b) (fun he => hab (congrArg Sum.inl (Sum.inl.inj he)))
      cases c with
      | inl c => exact ⟨.inl c,hc⟩
      | inr c => exact False.elim (no_two_shared Y hX a b c hc)
    | inr b =>
      obtain ⟨p,b⟩ := b
      obtain ⟨c,hc⟩ := hY (.inl a) (.inr b) (by simp)
      cases c with
      | inl c => exact False.elim (no_two_shared Y hX a c b (Y.reverse hc))
      | inr c => exact ⟨.inr (p,c),rfl,hc⟩
  | inr a =>
    obtain ⟨p,a⟩ := a
    cases b with
    | inl b =>
      obtain ⟨c,hc⟩ := hY (.inr a) (.inl b) (by simp)
      cases c with
      | inl c => exact False.elim (no_two_shared Y hX b c a (Y.rotate hc))
      | inr c => exact ⟨.inr (p,c),rfl,hc⟩
    | inr b =>
      obtain ⟨r,b⟩ := b
      by_cases h : p = r
      · subst r
        have hne : a ≠ b := fun he => hab (by simp [he])
        obtain ⟨c,hc⟩ := hY (.inr a) (.inr b) (by simpa)
        cases c with
        | inl c => exact ⟨.inl c,rfl,hc⟩
        | inr c => exact ⟨.inr (p,c),Or.inl ⟨rfl,rfl,hc⟩⟩
      · obtain ⟨s,hs⟩ := hV p r h
        obtain ⟨c,hc⟩ := latin_complete a b
        exact ⟨.inr (s,c),Or.inr ⟨hs,hc⟩⟩

def embed (hq : 0 < q) (a : α) : Carrier α x q := .inr (a,⟨0,hq⟩)

theorem embed_injective (hq : 0 < q) : Function.Injective (embed (x := x) (α := α) hq) := by
  intro a b he
  exact congrArg Prod.fst (Sum.inr.inj he)

theorem embed_edge_iff (hq : 0 < q) (a b c : α) :
    (product V Y).edge (embed hq a) (embed hq b) (embed hq c) ↔ V.edge a b c := by
  change (_ ∨ (V.edge a b c ∧ latin (⟨0,hq⟩ : Fin q) ⟨0,hq⟩ ⟨0,hq⟩)) ↔ _
  constructor
  · intro h
    rcases h with ⟨_,_,he⟩ | ⟨he,_⟩
    · exact False.elim ((Y.distinct he).1 rfl)
    · exact he
  · intro he
    exact Or.inr ⟨he,latin_zero q hq⟩

def act (f : α → α) : Carrier α x q → Carrier α x q
  | .inl a => .inl a
  | .inr (p,a) => .inr (f p,a)

def perm (g : Permutation α) : Permutation (Carrier α x q) where
  forward := act g.forward
  backward := act g.backward
  leftInv := by
    intro a
    cases a <;> simp [act,g.leftInv]
  rightInv := by
    intro a
    cases a <;> simp [act,g.rightInv]

theorem act_edge_iff (g : V.Automorphism) (a b c : Carrier α x q) :
    edge V Y (act g.forward a) (act g.forward b) (act g.forward c) ↔ edge V Y a b c := by
  have he (p r : α) : g.forward p = g.forward r ↔ p = r :=
    ⟨fun h => by simpa only [g.leftInv] using congrArg g.backward h,congrArg g.forward⟩
  cases a <;> cases b <;> cases c <;> simp [act,edge,he,g.edge_iff]

def extend (g : V.Automorphism) : (product V Y).Automorphism where
  toPermutation := perm g.toPermutation
  edge_iff := act_edge_iff V Y g

theorem extend_on (hq : 0 < q) (g : V.Automorphism) (a : α) :
    (extend V Y g).forward (embed hq a) = embed hq (g.forward a) := rfl

theorem extend_comp (g h : V.Automorphism) :
    extend V Y (h.comp g) = (extend V Y h).comp (extend V Y g) := by
  apply Automorphism.ext
  intro a
  cases a <;> rfl

def enum (L : List α) : List (Carrier α x q) :=
  (List.finRange x).map Sum.inl ++
    L.flatMap (fun p => (List.finRange q).map (fun a => Sum.inr (p,a)))

theorem enum_complete (L : List α) (hL : ∀ a, a ∈ L) :
    ∀ a : Carrier α x q, a ∈ enum L := by
  intro a
  cases a with
  | inl a => simp [enum,List.mem_finRange]
  | inr a =>
    obtain ⟨p,a⟩ := a
    apply List.mem_append.mpr (Or.inr ?_)
    exact List.mem_flatMap.mpr ⟨p,hL p,List.mem_map.mpr ⟨a,List.mem_finRange a,rfl⟩⟩

theorem enum_nodup (L : List α) (hn : L.Nodup) : (enum (x := x) (q := q) L).Nodup := by
  unfold enum
  apply List.nodup_append.mpr
  refine ⟨?_,?_,?_⟩
  · exact List.Pairwise.map Sum.inl (fun _ _ h he => h (Sum.inl.inj he)) (List.nodup_finRange x)
  · apply List.pairwise_flatMap.mpr
    constructor
    · intro p _
      exact List.Pairwise.map (fun a => Sum.inr (p,a))
        (fun _ _ h he => h (congrArg Prod.snd (Sum.inr.inj he))) (List.nodup_finRange q)
    · apply List.Pairwise.imp _ hn
      intro p r h a ha b hb he
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
      exact h (congrArg Prod.fst (Sum.inr.inj he))
  · intro a ha b hb he
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨p,_,hb⟩ := List.mem_flatMap.mp hb
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
    contradiction

theorem enum_length (L : List α) : (enum (x := x) (q := q) L).length = x+L.length*q := by
  unfold enum
  rw [List.length_append,List.length_map,List.length_finRange,List.length_flatMap]
  simp only [List.length_map,List.length_finRange]
  rw [show (fun _ : α => q) = Function.const α q from rfl,List.map_const,List.sum_replicate_nat]

/-- Cameron's Lemma 3, with the full homomorphic automorphism section. -/
theorem lemma3_from_subsystem (hV : V.Complete) (v : Nat) (hv : V.HasOrder v)
    (hY : Y.Complete) (hX : Y.Closed (fun z => ∃ a : Fin x, z = Sum.inl a))
    (hq : 0 < q) : V.HasEquivariantExtensionOfOrder (x+v*q) := by
  obtain ⟨L,hn,hL,hlen⟩ := hv
  refine ⟨Carrier α x q,product V Y,embed hq,extend V Y,?_,product_complete V Y hV hY hX,
    embed_injective hq,embed_edge_iff V Y hq,extend_on V Y hq,extend_comp V Y⟩
  refine ⟨enum L,enum_nodup L hn,enum_complete L hL,?_⟩
  rw [enum_length,hlen]

theorem lemma3 (hDW : DoyenWilson) (hV : V.Complete) (v : Nat) (hv : V.HasOrder v)
    (hx : Admissible x) (hy : Admissible (x+q)) (hgap : x+1 ≤ q) :
    V.HasEquivariantExtensionOfOrder (x+v*q) := by
  obtain ⟨Y,hY,hX⟩ := hDW x q hx hy hgap
  exact lemma3_from_subsystem V Y hV v hv hY hX (by omega)


/-- The arithmetic in Cameron's Theorem 2, simultaneously for both
admissible residues. Choose q=6*(w/6/v) and
x=6*((w/6)%v)+(w%6). -/
theorem order_parameters (v w : Nat) (hv : 0 < v) (hw : Admissible w) (hbig : 6*v^2 < w) :
    ∃ x q, Admissible x ∧ Admissible (x+q) ∧ x+1 ≤ q ∧ w = x+v*q := by
  let t := w/6
  let r := w%6
  let a := t/v
  let b := t%v
  let x := 6*b+r
  let q := 6*a
  have hw' : w = 6*t+r := (Nat.div_add_mod w 6).symm
  have ht : t = v*a+b := (Nat.div_add_mod t v).symm
  have hb : b < v := Nat.mod_lt t hv
  have hr : r = 1 ∨ r = 3 := hw
  have hvsq : v^2 = v*v := Nat.pow_two _
  have htv : v*v ≤ t := by omega
  have hav : v ≤ a := (Nat.le_div_iff_mul_le hv).mpr htv
  have hx : x % 6 = r := by
    change (6*b+r)%6 = r
    rw [Nat.add_comm,Nat.add_mul_mod_self_left]
    omega
  have hy : (x+q)%6 = r := by
    change (x+6*a)%6 = r
    rw [Nat.add_mul_mod_self_left,hx]
  refine ⟨x,q,?_,?_,?_,?_⟩
  · unfold Admissible; rw [hx]; exact hr
  · unfold Admissible; rw [hy]; exact hr
  · change 6*b+r+1 ≤ 6*a
    omega
  · change w = 6*b+r+v*(6*a)
    rw [hw',ht]
    simp only [Nat.mul_add]
    ac_rfl


/-- The arithmetic also covers the empty input system, with the original
system appearing as the common subsystem and no non-shared fibres. -/
theorem order_parameters_all (v w : Nat) (hw : Admissible w) (hbig : 6*v^2 < w) :
    ∃ x q, Admissible x ∧ Admissible (x+q) ∧ x+1 ≤ q ∧ w = x+v*q := by
  by_cases hv : 0 < v
  · exact order_parameters v w hv hw hbig
  · have he : v = 0 := by omega
    subst v
    refine ⟨w,6*(w+1),hw,?_,by omega,by simp⟩
    unfold Admissible at *
    rw [Nat.add_mul_mod_self_left]
    exact hw

/-- Cameron's Theorem 2 with the stronger group-action conclusion,
deduced entirely from the Doyen--Wilson subsystem theorem. -/
theorem cameron_large_orders (hDW : DoyenWilson) : CameronLargeOrders := by
  intro α V v w hV hv hw hbig
  obtain ⟨x,q,hx,hy,hgap,he⟩ := order_parameters_all v w hw hbig
  rw [he]
  exact lemma3 V hDW hV v hv hx hy hgap

end SteinerEPPA.CameronOrders

namespace SteinerEPPA.System

variable {α : Type} (M : System α)

/-- The Section 4 transfer from an arbitrary complete coherent witness
to every sufficiently large admissible order. -/
theorem witness_large_order_of_DoyenWilson {β : Type} (N : System β)
    (e : α → β) (ext : ∀ D E : M.ClosedCode, M.PartialAuto D E → Permutation β)
    (hM : M.Complete) (hN : N.Complete) (hW : M.IsCoherentWitness N e ext)
    (v w : Nat) (hv : N.HasOrder v) (hw : Admissible w) (hbig : 6*v^2 < w)
    (hDW : CameronOrders.DoyenWilson) : M.CompleteCoherentEPPAOfOrder w :=
  M.witness_of_equivariant_extension N e ext hM hW w
    (CameronOrders.cameron_large_orders hDW β N v w hN hv hw hbig)

/-- The all-admissible-orders consequence, relative only to Doyen--Wilson. -/
theorem canonical_all_large_orders_of_DoyenWilson (ground : List α) (hn : ground.Nodup)
    (hAll : ∀ x, x ∈ ground) (x₀ : α) (hM : M.Complete) (hn3 : 3 ≤ ground.length)
    (hDW : CameronOrders.DoyenWilson) :
    let d := M.canonicalPrepared ground hn hAll x₀
    ∃ L : List (FamilyPoint d.B), L.Nodup ∧ (∀ X, X ∈ L) ∧
      ∀ w, Admissible w → 6*L.length^8 < w → M.CompleteCoherentEPPAOfOrder w :=
  M.canonical_all_large_orders ground hn hAll x₀ hM hn3 (CameronOrders.cameron_large_orders hDW)

theorem canonical_readable_large_orders_of_DoyenWilson
    (ground : List α) (hn : ground.Nodup) (hAll : ∀ x, x ∈ ground) (x₀ : α)
    (hM : M.Complete) (hn3 : 3 ≤ ground.length)
    (hDW : CameronOrders.DoyenWilson) (w : Nat) (hw : Admissible w)
    (hbig : let h := (ground.length+1).log2
      6*(2^(2^(2^(h*(h+3)/2+1))))^8 < w) :
    M.CompleteCoherentEPPAOfOrder w :=
  M.canonical_readable_large_orders ground hn hAll x₀ hM hn3
    (CameronOrders.cameron_large_orders hDW) w hw hbig


/-- The smaller complete witness and its exact order relative to the
canonical ordinary witness, without any Doyen--Wilson hypothesis. -/
theorem canonical_smaller_complete_order (ground : List α) (hn : ground.Nodup)
    (hAll : ∀ x, x ∈ ground) (x₀ : α) (hM : M.Complete) (hn3 : 3 ≤ ground.length) :
    let d := M.canonicalPrepared ground hn hAll x₀
    ∃ (L : List (FamilyPoint d.B)) (v : Nat), L.Nodup ∧ (∀ X, X ∈ L) ∧
      v < L.length^4 ∧ M.CompleteCoherentEPPAOfOrder v := by
  classical
  let d := M.canonicalPrepared ground hn hAll x₀
  obtain ⟨L,P,hL,hAllL,hAllP,hbound⟩ :=
    M.canonical_smaller_witness_cardinality ground hn hAll x₀ hM hn3
  let Q := FiniteSets.dedup P
  have hQ : ∀ x, x ∈ Q := fun x => (FiniteSets.mem_dedup P x).mpr (hAllP x)
  have hle : Q.length ≤ P.length :=
    (FiniteSets.dedup_nodup P).length_le_of_subset (fun x hx => (FiniteSets.mem_dedup P x).mp hx)
  obtain ⟨hc,hW⟩ := d.smaller_witness hM
  exact ⟨L,Q.length,hL,hAllL,Nat.lt_of_le_of_lt hle hbound,d.SmallPoint,d.smallSystem,
    d.smallEmbed,(fun _ _ p => (d.smallExtend p).toPermutation),
    ⟨Q,FiniteSets.dedup_nodup P,hQ,rfl⟩,hc,hW⟩

theorem canonical_complete_sizes_of_DoyenWilson (ground : List α) (hn : ground.Nodup)
    (hAll : ∀ x, x ∈ ground) (x₀ : α) (hM : M.Complete) (hn3 : 3 ≤ ground.length)
    (hDW : CameronOrders.DoyenWilson) :
    let d := M.canonicalPrepared ground hn hAll x₀
    ∃ (L : List (FamilyPoint d.B)) (v : Nat), L.Nodup ∧ (∀ X, X ∈ L) ∧
      v < L.length^4 ∧ M.CompleteCoherentEPPAOfOrder v ∧
      (∀ w, Admissible w → 6*L.length^8 < w → M.CompleteCoherentEPPAOfOrder w) := by
  classical
  obtain ⟨L,v,hL,hAllL,hbound,hW⟩ := M.canonical_smaller_complete_order ground hn hAll x₀ hM hn3
  obtain ⟨P,hP,hAllP,hlarge⟩ := M.canonical_all_large_orders_of_DoyenWilson ground hn hAll x₀ hM hn3 hDW
  have he : L.length = P.length :=
    ((List.perm_ext_iff_of_nodup hL hP).mpr (fun x => iff_of_true (hAllL x) (hAllP x))).length_eq
  exact ⟨L,v,hL,hAllL,hbound,hW,by rw [he]; exact hlarge⟩

/-- An explicit integer version of the final manuscript bound,
unconditionally for one complete witness. -/
theorem canonical_readable_complete_order (ground : List α) (hn : ground.Nodup)
    (hAll : ∀ x, x ∈ ground) (x₀ : α) (hM : M.Complete) (hn3 : 3 ≤ ground.length) :
    let h := (ground.length+1).log2
    ∃ v, v < (2^(2^(2^(h*(h+3)/2+1))))^4 ∧ M.CompleteCoherentEPPAOfOrder v := by
  classical
  obtain ⟨L,v,hL,hAllL,hv,hW⟩ := M.canonical_smaller_complete_order ground hn hAll x₀ hM hn3
  obtain ⟨P,hP,hAllP,hbound⟩ := M.canonical_ordinary_complete_bound ground hn hAll x₀ hM
  have he : L.length = P.length :=
    ((List.perm_ext_iff_of_nodup hL hP).mpr (fun x => iff_of_true (hAllL x) (hAllP x))).length_eq
  rw [he] at hv
  exact ⟨v,Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_left hbound 4),hW⟩

end SteinerEPPA.System
