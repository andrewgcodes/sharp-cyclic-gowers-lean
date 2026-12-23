import OrdersShearGuard

/-! Take the infimum over all word paths. The bound for
the chain metric costs one dimension factor, using the
same ordered model. -/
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
open Gowers
open Control.Period (phase_norm)
variable {L : ℝ} {a b : ℂ}
open NearFour.Exact (Stable)
variable {p : ℕ} {f : ZMod p → Vec r} {g : ZMod p → ℂ}


theorem metric_word (hB : 1 ≤ B) (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B)
    (hg : Guard B x y a b) (P : Coefficients k r) :
    ‖b*e (evaluate P y)-a*e (evaluate P x)‖ ≤ rate k r B *
      (raw k r).model.wordDist (point (nearest P) x) (point (nearest P) y) := by
  apply Nil.le_mul_inf ((raw k r).model.word_costs_nonempty _ _)
    ((by norm_num : (0:ℝ) ≤ 2).trans (rate_ge k r hB))
  exact fun _ hl => guarded_word hB hx hy hg hl

theorem metric_dist (hB : 1 ≤ B) (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B)
    (hg : Guard B x y a b) (P : Coefficients k r) :
    ‖b*e (evaluate P y)-a*e (evaluate P x)‖ ≤ (rate k r B * dim k r) *
      (raw k r).model.dist (point (nearest P) x) (point (nearest P) y) := by
  rw [mul_assoc]
  exact (metric_word hB hx hy hg P).trans (mul_le_mul_of_nonneg_left
    ((raw k r).model.compare_word _ _).2 ((by norm_num : (0:ℝ) ≤ 2).trans (rate_ge k r hB)))

#print axioms metric_word
#print axioms metric_dist

end Cyclic.Orders.Joint.Shear
end
