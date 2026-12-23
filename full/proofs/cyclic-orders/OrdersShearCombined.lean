import OrdersShearProduct

/-! Control the original cubic and quadratic forms with
one common amplitude on the same ordered model. Large
integer tensor coefficients are used only in the point. -/
noncomputable section
namespace Cyclic.Orders.Joint.Shear
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {k r i j n A : ℕ}
open ArrayLift (Layer profile)
open Nil (Vec)
open Gowers
variable {s : ℕ} {B : ℝ} {a b : ℂ} {X Y : Vec r} {U V : Vec s}


abbrev CubicForm (r : ℕ) := Vec r →ₗ[ℝ] Vec r →ₗ[ℝ] Vec r →ₗ[ℝ] ℝ
abbrev QuadraticForm (s : ℕ) := Vec s →ₗ[ℝ] Vec s →ₗ[ℝ] ℝ

def jointPoint (F : CubicForm r) (H : QuadraticForm s) (X : Vec r) (U : Vec s) :=
  combine (point (nearest (trilinear F)) (repeatInput 3 X))
    (point (nearest (bilinear H)) (repeatInput 2 U))

def sensitivity (r s : ℕ) (B : ℝ) := jointRate 3 r 2 s B * (total r s : ℝ)

theorem common_dist (hB : 1 ≤ B) (hx : ‖X‖ ≤ B) (hy : ‖Y‖ ≤ B)
    (hu : ‖U‖ ≤ B) (hv : ‖V‖ ≤ B) (hg : PairGuard B X Y U V a b)
    (F : CubicForm r) (H : QuadraticForm s) :
    ‖b*e (F Y Y Y + H V V) - a*e (F X X X + H U U)‖ ≤
      sensitivity r s B * (combined r s).dist (jointPoint F H X U) (jointPoint F H Y V) := by
  have h := pair_dist hB (repeat_bound 3 hx) (repeat_bound 3 hy)
    (repeat_bound 2 hu) (repeat_bound 2 hv)
    (pair_repeat (by decide : 1 ≤ 3) (by decide : 1 ≤ 2) hB hg) (trilinear F) (bilinear H)
  rw [eval_trilinear,eval_trilinear,eval_bilinear,eval_bilinear] at h
  apply h.trans
  rw [sensitivity,mul_assoc,show (total r s:ℝ) = (dim 3 r:ℝ)+dim 2 s by
    rw [total_eq,Nat.cast_add],add_mul]
  apply mul_le_mul_of_nonneg_left _ ((by norm_num : (0:ℝ) ≤ 2).trans (jointRate_ge 3 r 2 s hB))
  have hp := combined_projection
    (point (nearest (trilinear F)) (repeatInput 3 X))
    (point (nearest (trilinear F)) (repeatInput 3 Y))
    (point (nearest (bilinear H)) (repeatInput 2 U))
    (point (nearest (bilinear H)) (repeatInput 2 V))
  exact add_le_add (mul_le_mul_of_nonneg_left (hp false) (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_left (hp true) (Nat.cast_nonneg _))

#print axioms common_dist

end Cyclic.Orders.Joint.Shear
end
