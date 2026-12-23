import OrdersShearMonomial

/-! Both orientations of a word step have the same
cost. The bound is taken at the point before the step,
so the size of the tensor never appears. -/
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


def Step (k r : ℕ) (v w : Vec (dim k r)) (B L : ℝ) :=
  ‖(view k r w).base - (view k r v).base‖ ≤ L ∧
  |constant k r w - constant k r v| ≤ B^k*L

theorem axis_move (hB : 1 ≤ B) (hv : ‖(view k r v).base‖ ≤ B)
    (i : Fin (dim k r)) (s : ℝ) :
    Step k r v ((raw k r).model.mul (axis i s) v) B |s| := by
  unfold Step constant
  rw [view_mul,view_axis,base_mul,poly_mul,add_sub_cancel_right,
    Pi.add_apply,add_sub_cancel_left]
  exact atom_bound hB hv (order k r i) s

theorem step_forward (hB : 1 ≤ B) (hv : ‖(view k r v).base‖ ≤ B)
    {a : Vec (dim k r)} (ha : Nil.Model.isAxis a) :
    Step k r v ((raw k r).model.mul a v) B ‖a‖ := by
  obtain ⟨i,s,rfl⟩ := ha
  rw [Nil.norm_axis]
  exact axis_move hB hv i s

theorem step_backward (hB : 1 ≤ B) (hv : ‖(view k r v).base‖ ≤ B)
    {a : Vec (dim k r)} (ha : Nil.Model.isAxis a) :
    Step k r v ((raw k r).model.mul ((raw k r).model.inv a) v) B ‖a‖ := by
  obtain ⟨i,s,rfl⟩ := ha
  rw [Nil.Model.inv_axis,Nil.norm_axis]
  simpa only [abs_neg] using axis_move hB hv i (-s)

#print axioms axis_move
#print axioms step_forward
#print axioms step_backward

end Cyclic.Orders.Joint.Shear
end
