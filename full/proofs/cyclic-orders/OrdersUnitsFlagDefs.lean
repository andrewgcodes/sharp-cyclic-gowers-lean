import OrdersNearFourDefs
import CoordBase

/-! A subspace of the passive slots is cut out by polynomial-size
integer rows. Uniformly over this data, a second integral map with
logarithmically many rows leaves a kernel with short lattice lifts. -/
noncomputable section
namespace Cyclic.Orders.Flag
open NearFour (Vec)
set_option autoImplicit false

def ProjectionCut (r : ℕ) : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∃ C : ℕ, 1 ≤ C ∧ ∀ t : ℕ, 2 ≤ t →
    ∀ {d h : ℕ}, d ≤ A*t^(r+1) → h ≤ A*t^(r+1) →
      ∀ B : Vec d →ₗ[ℝ] Vec h,
        (∀ x, Coord.integral x → Coord.integral (B x)) →
        (∀ x, ‖B x‖ ≤ (2:ℝ)^(A*t^2)*‖x‖) →
      ∃ u ≤ C*t^2, ∃ b : Vec d →ₗ[ℝ] Vec u,
        (∀ x, Coord.integral x → Coord.integral (b x)) ∧
        (∀ x, ‖b x‖ ≤ (2:ℝ)^(C*t^2)*‖x‖) ∧
        (∀ x, B x = 0 → b x = 0 → ∃ z : Vec d, Coord.integral z ∧
          B z = 0 ∧ b z = 0 ∧ ‖x-z‖ ≤ (2:ℝ)^(C*t^(r+1)))

end Cyclic.Orders.Flag
end
