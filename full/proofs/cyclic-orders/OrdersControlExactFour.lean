import OrdersControlExactFourRate
import OrdersControlExactFourRound

/-! Guarded homogeneous phases with unrestricted real coefficients.
The same real-analytic clock works at every period. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open scoped Classical BigOperators
set_option autoImplicit false

open Primitive

theorem cubic_block : CubicBlock := by
  intro A hA
  obtain ⟨C,hC,h⟩ := realize A hA
  refine ⟨C,hC,?_⟩
  intro n p r _ hn hr u w hu T a φ N _ t q
  have hr' : r ≤ (A*n)^2 := hr.trans (Nat.le_self_pow (by decide) _)
  have hdim : Fintype.card (Fin r × Fin r) ≤ (A*n)^2 := by
    rw [Fintype.card_prod,Fintype.card_fin,← sq]
    exact Nat.pow_le_pow_left hr _
  exact h (cubicShape r) hn hr' hdim hu (fun z => T z z z)
    (cubic (budget_min hn) (letter_bound hA hn hr') T) a φ t q

theorem quadratic_block : QuadraticBlock := by
  intro A hA
  obtain ⟨C,hC,h⟩ := realize A hA
  refine ⟨C,hC,?_⟩
  intro n p r _ hn hr u w hu T a φ N _ t q
  have hr' : r ≤ (A*n)^2 := by
    rw [mul_pow]
    exact hr.trans (Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) _))
  exact h (quadShape r) hn hr' (by simp) hu (fun z => T z z)
    (quadratic (budget_min hn) (letter_bound hA hn hr') T) a φ t q

#print axioms cubic_block
#print axioms quadratic_block
end Cyclic.Orders.NearFour.Exact
end
