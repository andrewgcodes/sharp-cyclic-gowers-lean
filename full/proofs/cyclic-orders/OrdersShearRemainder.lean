import OrdersShearVariation

/-! Only the coefficientwise rounding remainder requires
a direct continuity estimate. Its bound is independent of
the heights of the original real coefficients. -/
noncomputable section
namespace Cyclic.Orders.Joint.Shear
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {k r i j n A : ℕ}
open ArrayLift (Layer profile)
open Nil (Vec)
open Nil (axis)
variable {v w : Vec (dim k r)} {P : Coefficients k r} {x y : Shifts k r}
variable {B : ℝ}
variable {L : ℝ}


def residualRate (k r : ℕ) (B : ℝ) : ℝ := (r+1:ℝ)^k * (k*B^k)

theorem variation (hB : 1 ≤ B) (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B)
    (hp : ∀ a, |P a| ≤ 1) :
    |evaluate P y - evaluate P x| ≤ residualRate k r B * ‖y-x‖ := by
  unfold evaluate shift
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have ht (a : Address k r) :
      |P a * entry y a (origin k r) - P a * entry x a (origin k r)| ≤
        k*B^k*‖y-x‖ := by
    rw [← mul_sub,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hp a)).trans (monomial_variation hB hx hy a)
  refine (sum_le_sum (s:=univ) (fun a _ => ht a)).trans_eq ?_
  simp only [sum_const,card_univ,nsmul_eq_mul,Address,Fintype.card_fun,
    Fintype.card_fin,Fintype.card_option,Nat.cast_pow,Nat.cast_add,Nat.cast_one,residualRate,
    mul_assoc]

theorem variation_round (hB : 1 ≤ B) (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B)
    (P : Coefficients k r) :
    |(evaluate P y - evaluate P x) - (evaluate (nearest P) y - evaluate (nearest P) x)| ≤
      residualRate k r B * ‖y-x‖ := by
  have hh := variation (P:=P-nearest P) hB hx hy
    (fun a => (nearest_bound P a).trans (by norm_num))
  rw [evaluate_sub,evaluate_sub] at hh
  rwa [sub_sub_sub_comm]

#print axioms variation
#print axioms variation_round

end Cyclic.Orders.Joint.Shear
end
