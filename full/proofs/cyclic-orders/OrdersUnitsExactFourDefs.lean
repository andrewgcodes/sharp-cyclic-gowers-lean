import OrdersShortExactFourDefs
import CoordBase

/-! A short list of integral functionals cuts the kernel of an
integral map down to a subspace admitting bounded integral rounding. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
set_option autoImplicit false

def ProjectionCut : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∃ C : ℕ, 1 ≤ C ∧ ∀ t : ℕ, 2 ≤ t →
    ∀ {r h : ℕ}, r ≤ A*t^10 → h ≤ A*t^10 →
      ∀ B : Vec r →ₗ[ℝ] Vec h,
        (∀ x, Coord.integral x → Coord.integral (B x)) →
        (∀ x, ‖B x‖ ≤ (2:ℝ)^(A*t^8)*‖x‖) →
      ∃ u ≤ C*t^8, ∃ b : Vec r →ₗ[ℝ] Vec u,
        (∀ x, Coord.integral x → Coord.integral (b x)) ∧
        (∀ x, ‖b x‖ ≤ (2:ℝ)^(C*t^8)*‖x‖) ∧
        (∀ x, B x = 0 → b x = 0 → ∃ z : Vec r, Coord.integral z ∧
          B z = 0 ∧ b z = 0 ∧ ‖x-z‖ ≤ (2:ℝ)^(C*t^10))

end Cyclic.Orders.NearFour.Exact
end
