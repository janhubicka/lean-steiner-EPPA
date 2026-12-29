import Std

namespace SteinerEPPA

/-- The cancellation identity for the choice τ_Q σ_p τ_P. This checks only
its coherence once the relabellings compose and the middle flip is an involution. -/
theorem conjugated_composition {α : Type u}
    (τP τQ τR σp σq σqp : α → α)
    (hτQ : ∀ x, τQ (τQ x) = x)
    (hσ : ∀ x, σqp x = σq (σp x)) (x : α) :
    τR (σq (τQ (τQ (σp (τP x))))) = τR (σqp (τP x)) := by
  rw [hτQ, hσ]

end SteinerEPPA
