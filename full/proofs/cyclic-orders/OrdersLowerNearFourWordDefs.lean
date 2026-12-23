import OrdersNearFourDefs

/-! Finite Fourier separation in the character group. The conclusion
uses the iterated sumset in the pointwise finite-set monoid. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open scoped Classical Pointwise
set_option autoImplicit false

def FourierWord : Prop :=
  ∀ a : ℕ, 1 ≤ a → ∃ c : ℕ, 1 ≤ c ∧ ∀ {n : ℕ}, 2 ≤ n →
    ∀ {G : Type} [AddCommGroup G] [Fintype G],
    Real.log (Fintype.card G) ≤ (2:ℝ)^n →
      ∀ S : Finset (Fourier.Char G), 0 ∈ S → (∀ x ∈ S, -x ∈ S) →
      ∀ y : Fourier.Char G,
        (∀ w : G, (∀ x ∈ S, ‖x w - 1‖ ≤ Sharp.eps (a*n)) → ‖y w - 1‖ ≤ 1/2) →
        y ∈ (2^(c*n) : ℕ) • S

end Cyclic.Orders.NearFour
end
