import OrdersShearPairRepeat
import OrdersApexExactFourPivot

/-! Write a real tensor as a sum of monomials, one
variable in every slot. Repetition of inputs is allowed
after forming these coefficients. -/
noncomputable section
namespace Cyclic.Orders.Joint.Shear
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {k r i j n A : ℕ}
open ArrayLift (Layer profile)
open Nil (Vec)
open NearFour.Exact.Pivot (expansion)


lemma evaluate_sum {I : Type} [Fintype I] (A : I → Coefficients k r) (x : Shifts k r) :
    evaluate (∑ i, A i) x = ∑ i, evaluate (A i) x := by
  simp only [evaluate,shift,Finset.sum_apply,sum_mul]
  exact sum_comm

lemma evaluate_term (a : Fin k → Fin r) (v : ℝ) (x : Shifts k r) :
    evaluate (term (fun j => some (a j)) v) x = v * ∏ j, x j (a j) := by
  simp only [evaluate,shift_term,entry,origin,piece]

def bilinear (F : Vec r →ₗ[ℝ] Vec r →ₗ[ℝ] ℝ) : Coefficients 2 r :=
  ∑ i : Fin r, ∑ j : Fin r,
    term (fun a => some (![i,j] a))
      (F (NearFour.Exact.Pivot.axis i) (NearFour.Exact.Pivot.axis j))

def trilinear (F : Vec r →ₗ[ℝ] Vec r →ₗ[ℝ] Vec r →ₗ[ℝ] ℝ) : Coefficients 3 r :=
  ∑ i : Fin r, ∑ j : Fin r, ∑ l : Fin r,
    term (fun a => some (![i,j,l] a))
      (F (NearFour.Exact.Pivot.axis i) (NearFour.Exact.Pivot.axis j) (NearFour.Exact.Pivot.axis l))

#print axioms evaluate_sum
#print axioms evaluate_term

end Cyclic.Orders.Joint.Shear
end
