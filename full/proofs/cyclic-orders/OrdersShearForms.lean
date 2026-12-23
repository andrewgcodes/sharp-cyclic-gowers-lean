import OrdersShearTensor

/-! Recover the original multilinear maps on the
diagonal of the repeated inputs. The expansion keeps
both the sign and every real coefficient. -/
noncomputable section
namespace Cyclic.Orders.Joint.Shear
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {k r i j n A : ℕ}
open ArrayLift (Layer profile)
open Nil (Vec)
open NearFour.Exact.Pivot (expansion)


theorem eval_bilinear (F : Vec r →ₗ[ℝ] Vec r →ₗ[ℝ] ℝ) (u : Vec r) :
    evaluate (bilinear F) (repeatInput 2 u) = F u u := by
  conv_rhs => rw [← expansion u]
  simp only [bilinear,evaluate_sum,evaluate_term,Fin.prod_univ_two,repeatInput,
    Matrix.cons_val_zero,Matrix.cons_val_one,map_sum,map_smul,LinearMap.sum_apply,
    LinearMap.smul_apply,smul_eq_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp only [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  ring

theorem eval_trilinear (F : Vec r →ₗ[ℝ] Vec r →ₗ[ℝ] Vec r →ₗ[ℝ] ℝ) (u : Vec r) :
    evaluate (trilinear F) (repeatInput 3 u) = F u u u := by
  conv_rhs => rw [← expansion u]
  simp only [trilinear,evaluate_sum,evaluate_term,Fin.prod_univ_three,repeatInput,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,map_sum,map_smul,
    LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  conv_lhs =>
    arg 2
    ext i
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_comm]
  simp only [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  refine sum_congr rfl fun i _ => ?_
  ring!

#print axioms eval_bilinear
#print axioms eval_trilinear

end Cyclic.Orders.Joint.Shear
end
