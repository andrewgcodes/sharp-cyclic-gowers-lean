import GowersFourier

/-! The weighted quadratic symmetry test for a translated frequency graph. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Gowers
open scoped ComplexConjugate BigOperators
set_option autoImplicit false

def QuadraticWeyl : Prop :=
  ∀ {p : ℕ} [Fact (Nat.Prime p)], 2 < p → ∀ {f : ZMod p → ℂ}, (∀ x, ‖f x‖ ≤ 1) →
    ∀ {w : ZMod p → ℝ}, (∀ y, 0 ≤ w y) → (𝔼 y, w y) = 1 →
    ∀ (l : ZMod p → ZMod p) (α : ZMod p) {κ : ℝ}, 0 < κ →
    κ ≤ 𝔼 t, w t * ‖hat (delta t f) (l t + α)‖^2 →
    κ^4 ≤ 𝔼 t, 𝔼 s, w t * w s *
      ‖𝔼 v, (w v:ℂ) * chi (l t-l s) v * conj (chi (t-s) (l v))‖

end Cyclic.Orders.NearFour.Exact
end
