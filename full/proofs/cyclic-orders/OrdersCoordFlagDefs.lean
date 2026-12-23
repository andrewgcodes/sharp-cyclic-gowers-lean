import OrdersCoordExactFourDefs

/-! The projected primitive at fixed order. The state and its
small-shift constants use the active scale. Only the block count
uses the larger passive scale. -/
namespace Cyclic.Orders.Flag
open NearFour
open Sharp (eps)
set_option autoImplicit false

def Project (r : ℕ) : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∃ C : ℕ, 1 ≤ C ∧ ∀ t : ℕ, 2 ≤ t →
    ∀ {p m d : ℕ} [NeZero p], m ≤ A*t^2 → d ≤ A*t^(r+1) →
      ∀ (γ : Fin m → ZMod p) (χ : Fin d → ZMod p), (∃ i, γ i = 1) →
      ∃ u ≤ C*t^2, ∃ q ≤ C*t^2,
        Nonempty (Exact.Projection γ χ u q ((2:ℝ)^(C*t^2)) (eps (A*t^2)) (2^(C*t^(r+1))))

end Cyclic.Orders.Flag
