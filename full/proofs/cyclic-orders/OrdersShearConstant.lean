import OrdersShearView

/-! Evaluation is the constant coefficient after
translation. The constant term of a lifted tensor is its
value minus its value at the origin. -/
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


def origin (k r : ℕ) : Address k r := fun _ => none

def evaluate (P : Coefficients k r) (u : Shifts k r) := shift u P (origin k r)

def constant (k r : ℕ) (v : Vec (dim k r)) := (view k r v).poly (origin k r)

lemma evaluate_zero (P : Coefficients k r) : evaluate P 0 = P (origin k r) := by
  rw [evaluate,shift_zero]

lemma evaluate_sub (P Q : Coefficients k r) (u : Shifts k r) :
    evaluate (P-Q) u = evaluate P u - evaluate Q u := by
  simp only [evaluate,shift_sub,Pi.sub_apply]

lemma point_base (P : Coefficients k r) (u : Shifts k r) : (view k r (point P u)).base = u := by
  rw [view_point]
  rfl

lemma point_constant (P : Coefficients k r) (u : Shifts k r) :
    constant k r (point P u) = evaluate P u - evaluate P 0 := by
  rw [constant,view_point,evaluate_zero]
  rfl

theorem equiv_point (h : (raw k r).model.EquivMod v (point P y))
    (hb : (view k r v).base = y) (x : Shifts k r) :
    ArrayLift.Whole ((evaluate P y - evaluate P x) -
      (constant k r v - constant k r (point P x))) := by
  have hh := equiv_coeff h (hb.trans (point_base P y).symm) (origin k r)
  change ArrayLift.Whole (constant k r (point P y) - constant k r v) at hh
  rw [point_constant] at hh ⊢
  convert hh using 1
  ring

#print axioms evaluate_zero
#print axioms evaluate_sub
#print axioms point_base
#print axioms point_constant
#print axioms equiv_point

end Cyclic.Orders.Joint.Shear
end
