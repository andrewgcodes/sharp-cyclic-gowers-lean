import OrdersOrderedExactFourDefs

/-! A one-axis cover for sums of differences of slope classes.
Only the affine rank of the observation tuple enters the cost. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Finset Sharp
open Cube (pr pr_mono)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false


def RowCover : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∃ C : ℕ, 1 ≤ C ∧ ∀ t : ℕ, 2 ≤ t →
    ∀ {p r : ℕ} [Fact (Nat.Prime p)] {I : Type} [Fintype I]
    (Y : ZMod p → Vec r) (χ : Fin r → ZMod p), Lifts (A*t^8) Y →
    (∀ i x, ∃ m : ℤ, Y x i = ((χ i*x).val:ℝ)/p + m) →
    ∀ (E : ZMod p → Prop) (P : Finset I) (f : ZMod p → I → ℝ)
      (a : I → ℝ) (v : I → Vec r), eps (A*t^8) ≤ pr E →
    (∀ x, E x → ∀ i, |f x i| ≤ (2:ℝ)^(A*t^9)) →
    (∃ d ≤ A*t^8, ∃ U : Vec d →ₗ[ℝ] (I → ℝ), ∃ c : I → ℝ,
      ∀ x, E x → ∃ z, f x = c + U z) →
    (∀ x, E x → ∀ i, ∃ m : ℤ, f x i - (a i + ∑ j, v i j*Y x j) = (m:ℝ)) →
    HalvingCover (sums (2^(t^9)) (deltas (fun i => slopeMk χ (v i)) P)) (slopeCell χ 2) (C*t^17)

end Cyclic.Orders.NearFour.Exact
end
