import OrdersApexTwo
import OrdersApexOptimal
import OrdersApexTransfer
import OrdersLower

/-! The upper bound and obstruction use the same model class and
both metrics on the upper side. Order two needs no rank hypothesis. -/
noncomputable section
namespace Cyclic.Orders.Goal
open Nil.Transfer
set_option autoImplicit false
variable {s : ℕ}

theorem periodic_lower_all (hs : 2 ≤ s) : PeriodicLower s := by
  rcases hs.eq_or_lt with h|h
  · subst s
    exact periodic_lower_two
  exact Nil.Lower.periodic_lower s h

theorem optimal_of_upper (hs : 2 ≤ s) (h : ExactUpper s) : OptimalDimension s :=
  optimal_dimension h (periodic_lower_all hs)

theorem sharp_of_blocks (hs : 2 ≤ s) (pull : PullBlocks s) (hp : BlocksPrime s) :
    ExactUpper s ∧ PeriodicLower s ∧ OptimalDimension s ∧
      IsLeast {e : ℝ | Attainable s e} ((s-2 : ℕ):ℝ) := by
  have upper := exact_upper_of_blocks hs pull hp
  have lower := periodic_lower_all hs
  have result := optimal_dimension upper lower
  exact ⟨upper,lower,result,result.least⟩

#print axioms periodic_lower_all
#print axioms optimal_of_upper
#print axioms sharp_of_blocks
end Cyclic.Orders.Goal
end
