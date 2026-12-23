import OrdersCoefficientsNearFourRoundDefs

/-! The reduction with all short periods removed. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Metric
open Module
open Sharp (eps)
open scoped Classical
set_option autoImplicit false

def Separated : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 2 ≤ n →
    ∀ {p : ℕ} [Fact (Nat.Prime p)] {G E : Type} [AddCommGroup G]
      [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
    finrank ℝ E ≤ 2^(A*n) → ∀ (π : E →+ G), Far π ((2:ℝ)^(C*n)) →
    ∀ (S : ZMod p → Prop) (f : ZMod p → G), eps (A*n) ≤ Cube.pr (Good π S f) →
      ∃ (T : ZMod p → Prop) (g : ZMod p → G), (∀ x, T x → S x) ∧
        eps (C*n) ≤ Cube.pr (Quadruples T g) ∧
        ∀ x, T x → Close π ((2:ℝ)^(C*n)) (f x - g x)

end Cyclic.Orders.NearFour.Metric
end
