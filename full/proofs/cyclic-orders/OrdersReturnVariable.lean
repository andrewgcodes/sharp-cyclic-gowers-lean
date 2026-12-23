import OrdersReturnVariableAt
import OrdersCoordVariable

/-! The exact common-top rows used in the second forward step.
The prime threshold is chosen before the labels and the error parameter. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Sharp (eps)
set_option autoImplicit false

theorem reduce_mixed (k j a b : ℕ) (hj : 1 ≤ j) (he : Exact (j-1) a b) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ L : ℕ, 2 ≤ L → ∃ R : ℕ, ∀ {p : ℕ} [Fact (Nat.Prime p)],
      R ≤ p → ∀ {η : ℝ}, eps L ≤ η → C*η ≤ 1 →
      ∀ g : Domain p a b → ℝ, MixedExpansion k j L η g → ReducedExpansion k j (L^C) (C*η) g :=
  RowReturn.of_laws k j a b (metric_laws k j a b hj he)

#print axioms reduce_mixed
end Cyclic.Orders.Agreement
end
