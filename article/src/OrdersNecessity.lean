import OrdersLower
import OrdersApexTwo
import OrdersApexOptimal

/-! The lower bound does not require any upper or regularity input. -/
namespace Cyclic.Orders
open Goal
set_option autoImplicit false

theorem periodic_lower (s : ℕ) (hs : 2 ≤ s) : Goal.PeriodicLower s := by
  rcases Nat.eq_or_lt_of_le hs with h|h
  · subst s
    exact Goal.periodic_lower_two
  exact Nil.Lower.periodic_lower s h

theorem optimal_of_exact {s : ℕ} (hs : 2 ≤ s) (hu : Goal.ExactUpper s) :
    Goal.OptimalDimension s :=
  Goal.optimal_dimension hu (periodic_lower s hs)

#print axioms periodic_lower
#print axioms optimal_of_exact
end Cyclic.Orders
