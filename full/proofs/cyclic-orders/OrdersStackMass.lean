import OrdersWidePrivate
import OrdersReturnNearFourWord

/-! Cancel repeated endpoints only after the validity
conditions on the original word have been checked. -/
noncomputable section
namespace Cyclic.Orders.Joint.Stack
open Finset
open Denom.Exact (IBox)
open Sharp (eps)
open Cube (pr)
open Ordered (Idx)
open Menu (eval cost)
open NearFour (Formal)
open NearFour.Exact.Spectral (boxBalls)
open scoped Classical BigOperators
set_option autoImplicit false
variable {H I : Type} [Fintype H] [Fintype I] [AddCommGroup I]
   {l n k d r e A m : ℕ} {W : Fin d → ℝ} {U : Fin r → ℝ}



def net (w : Formal H) (x : H) := (∑ y, w (x,y)) - ∑ y, w (y,x)

lemma sign_cost (f : H → ℤ) : cost (-f) = cost f := by
  simp only [cost,Pi.neg_apply,Int.natAbs_neg]

lemma net_mass (w : Formal H) : cost (net w) ≤ w.length*2 := by
  let f := fun x => ∑ y, w (x,y)
  let g := fun x => ∑ y, w (y,x)
  have h : cost f ≤ w.length := by
    rw [cost,Formal.length,Fintype.sum_prod_type]
    exact sum_le_sum fun x _ => Int.natAbs_sum_le _ _
  have h' : cost g ≤ w.length := by
    rw [cost,Formal.length,Fintype.sum_prod_type,sum_comm (s:=univ) (t:=univ)
      (f:=fun x y => (w (x,y)).natAbs)]
    exact sum_le_sum fun x _ => Int.natAbs_sum_le _ _
  rw [mul_two]
  exact (Test.cost_sub f g).trans (Nat.add_le_add h h')

theorem net_eval (w : Formal H) (f : H → ℝ) : eval f (net w) = w.eval f := by
  simp only [net,eval,Formal.eval,Fintype.sum_prod_type,sub_smul,sum_sub_distrib,
    sum_smul,smul_sub]
  congr 1
  exact sum_comm

#print axioms net_mass
#print axioms net_eval
end Cyclic.Orders.Joint.Stack
end
