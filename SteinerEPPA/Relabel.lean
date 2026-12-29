import SteinerEPPA.Parity

namespace SteinerEPPA

/-- A bijection, using the core Lean library (no Mathlib dependency). -/
structure Permutation (α : Type u) where
  forward : α → α
  backward : α → α
  leftInv : ∀ x, backward (forward x) = x
  rightInv : ∀ x, forward (backward x) = x

namespace Permutation

variable {α : Type u}

def symm (p : Permutation α) : Permutation α := ⟨p.backward, p.forward, p.rightInv, p.leftInv⟩

def comp (q p : Permutation α) : Permutation α where
  forward := fun x => q.forward (p.forward x)
  backward := fun x => p.backward (q.backward x)
  leftInv := fun x => by rw [q.leftInv, p.leftInv]
  rightInv := fun x => by rw [p.rightInv, q.rightInv]

theorem forward_injective (p : Permutation α) : Function.Injective p.forward := by
  intro x y he
  simpa only [p.leftInv] using congrArg p.backward he

theorem backward_injective (p : Permutation α) : Function.Injective p.backward := p.symm.forward_injective

/-- A permutation is determined by its forward map. -/
@[ext] theorem ext (p q : Permutation α) (h : ∀ x, p.forward x = q.forward x) : p = q := by
  have hf := funext h
  have hb : p.backward = q.backward := by
    funext x
    have H := h (p.backward x)
    rw [p.rightInv] at H
    exact (q.leftInv (p.backward x)).symm.trans (congrArg q.backward H).symm
  cases p
  cases q
  cases hf
  cases hb
  rfl

theorem map_ground_perm (p : Permutation α) (ground : List α)
    (hn : ground.Nodup) (hAll : ∀ a, a ∈ ground) : (ground.map p.forward).Perm ground := by
  have hn' : (ground.map p.forward).Nodup :=
    List.Pairwise.map p.forward (fun a b hab he => hab (p.forward_injective he)) hn
  apply (List.perm_ext_iff_of_nodup hn' hn).2
  intro a
  constructor
  · intro _
    exact hAll a
  · intro _
    exact List.mem_map.mpr ⟨p.backward a, hAll _, p.rightInv a⟩

end Permutation

namespace Parity

variable {α : Type u} {κ : Type v} (member : α → κ → Bool)

/-- A permutation of ground points and its induced permutation of candidates. -/
structure Relabel where
  point : Permutation α
  candidate : Permutation κ
  incidence : ∀ i T, member (point.forward i) (candidate.forward T) = member i T

namespace Relabel

variable {member}

theorem incidence_backward (s : Relabel member) (i : α) (T : κ) :
    member (s.point.backward i) (s.candidate.backward T) = member i T := by
  simpa only [s.point.rightInv, s.candidate.rightInv] using
    (s.incidence (s.point.backward i) (s.candidate.backward T)).symm

def symm (s : Relabel member) : Relabel member :=
  ⟨s.point.symm, s.candidate.symm, s.incidence_backward⟩

def comp (q p : Relabel member) : Relabel member :=
  ⟨q.point.comp p.point, q.candidate.comp p.candidate, fun i T => by
    change member (q.point.forward (p.point.forward i)) (q.candidate.forward (p.candidate.forward T)) = member i T
    rw [q.incidence, p.incidence]⟩

end Relabel

def relabelRows (s : Relabel member) (v : Rows member) : Rows member := fun i =>
  ⟨fun T => (v (s.point.backward i)).val (s.candidate.backward T),
    fun T h => (v (s.point.backward i)).property _ ((s.incidence_backward i T).trans h)⟩

theorem relabelRows_at (s : Relabel member) (v : Rows member) (i : α) (T : κ) :
    (relabelRows member s v (s.point.forward i)).val (s.candidate.forward T) = (v i).val T := by
  change (v (s.point.backward (s.point.forward i))).val (s.candidate.backward (s.candidate.forward T)) = (v i).val T
  rw [s.candidate.leftInv]
  exact congrArg (fun j => (v j).val T) (s.point.leftInv i)

/-- Relabelling changes the order but not the parity of the valuation bits. -/
theorem edgeParity_relabel (ground : List α) (hn : ground.Nodup) (hAll : ∀ i, i ∈ ground)
    (s : Relabel member) (E F : κ → Bool) (hE : ∀ T, F (s.candidate.forward T) = E T)
    (T : κ) (v : Rows member) :
    edgeParity member ground F (s.candidate.forward T) (relabelRows member s v) =
      edgeParity member ground E T v := by
  unfold edgeParity
  rw [hE]
  have hp := (s.point.map_ground_perm ground hn hAll).filter
    (fun i => member i (s.candidate.forward T))
  rw [List.filter_map] at hp
  have hm : (fun i => member i (s.candidate.forward T)) ∘ s.point.forward = (fun i => member i T) :=
    funext (fun i => s.incidence i T)
  rw [hm] at hp
  change ((points member ground T).map s.point.forward).Perm (points member ground (s.candidate.forward T)) at hp
  have H := xorSum_perm (fun i => (relabelRows member s v i).val (s.candidate.forward T)) hp
  rw [xorSum_map] at H
  rw [← H]
  congr 1
  apply xorSum_congr
  intro i _
  exact relabelRows_at member s v i T

/-- A partial automorphism preserves the restricted edge indicators if its
chosen relabelling extends that partial automorphism on the domain. -/
theorem restricted_relabel (s : Relabel member) (E : κ → Bool) (P Q : α → Bool)
    (hPQ : ∀ i, Q (s.point.forward i) = P i)
    (hE : ∀ T, (∀ i, member i T = true → P i = true) → E (s.candidate.forward T) = E T)
    (T : κ) : restricted member E Q (s.candidate.forward T) = restricted member E P T := by
  classical
  have hcontain : (∀ i, member i (s.candidate.forward T) = true → Q i = true) ↔
      ∀ i, member i T = true → P i = true := by
    constructor
    · intro h i hi
      rw [← hPQ]
      apply h
      rw [s.incidence]
      exact hi
    · intro h i hi
      rw [← s.point.rightInv i, hPQ]
      apply h
      rw [← s.incidence (s.point.backward i) T, s.point.rightInv]
      exact hi
  by_cases h : ∀ i, member i T = true → P i = true
  · have H := hcontain.mpr h
    unfold restricted
    rw [hE T h, show decide (∀ i, member i (s.candidate.forward T) = true → Q i = true) = true from decide_eq_true H,
      show decide (∀ i, member i T = true → P i = true) = true from decide_eq_true h]
  · have H : ¬ ∀ i, member i (s.candidate.forward T) = true → Q i = true := fun H => h (hcontain.mp H)
    unfold restricted
    simp [h, H]

end Parity
end SteinerEPPA
