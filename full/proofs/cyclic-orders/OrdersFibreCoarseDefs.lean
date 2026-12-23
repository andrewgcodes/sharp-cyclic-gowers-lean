import OrdersAgreementDefs
import OrdersCoefficientsDefs
import OrdersCoefficientsMetric
import ShortLiftCompression

/-! The global metric conclusion. The same list works for every cube.
Both its generators and the correction take values sourced in the
original defect alphabet, including when the initial radius is zero. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Finset Coefficients Denom.Exact
open scoped Classical BigOperators
set_option autoImplicit false

def CoarseGlobal (r : ℕ) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → ∃ P : ℕ, ∀ {p e t : ℕ} [Fact (Nat.Prime p)],
    P ≤ p → ∀ {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V],
    (∀ x : H, p^e • x = 0) → ∀ (B : Balls V), Short.Lift.Stable B →
    ∀ (D : Finset V), D.card ≤ 2^n → ∀ f : H → V,
    (∀ x : Params r H, ∃ z ∈ D, B.near t (alt (fun w => f (slot w x)) - z)) →
    ∃ (T : H → V) (d : ℕ) (U : Fin d → V), d ≤ n^C ∧ (Cube.values T).card ≤ 2^(n^C) ∧
      (∀ i, Uses (n^C) D (U i)) ∧ (∀ x, Uses (n^C) D (T x)) ∧
      ∀ x : Params r H, Thick B (n^C*t) (IBox (n^C) U) (alt (fun w => (f - T) (slot w x)))

end Cyclic.Orders.Agreement
end
