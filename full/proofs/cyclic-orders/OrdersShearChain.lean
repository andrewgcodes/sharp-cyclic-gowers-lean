import OrdersShearMove

/-! A path of word cost at most one stays inside the
original base box enlarged by one. The bound on the constant
coefficient accumulates additively along the path. -/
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
variable {L M : ℝ} {u : Vec (dim k r)}


lemma Step.refl (k r : ℕ) (v : Vec (dim k r)) (B : ℝ) : Step k r v v B 0 := by
  simp [Step]

lemma Step.append (h : Step k r u v B L) (h' : Step k r v w B M) :
    Step k r u w B (L+M) := by
  constructor
  · rw [add_comm]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (view k r v).base _).trans
      (add_le_add h'.1 h.1)
  rw [mul_add,add_comm]
  exact (abs_sub_le _ (constant k r v) _).trans (add_le_add h'.2 h.2)

lemma Step.stays (h : Step k r u v (B+1) L) (hu : ‖(view k r u).base‖ ≤ B)
    (hl : L ≤ 1) : ‖(view k r v).base‖ ≤ B+1 := by
  rw [add_comm B]
  exact (norm_le_norm_sub_add _ (view k r u).base).trans (add_le_add (h.1.trans hl) hu)

theorem short_chain (hB : 1 ≤ B) (hv : ‖(view k r v).base‖ ≤ B)
    (h : (raw k r).model.Chain Nil.Model.isAxis v w L) (hl : L ≤ 1) :
    Step k r v w (B+1) L := by
  have hb : 1 ≤ B+1 := by linarith
  induction h with
  | refl => exact Step.refl _ _ _ _
  | @step y l _ a ha ih =>
    have hle : l ≤ 1 := (le_add_of_nonneg_right (norm_nonneg a)).trans hl
    have hm := ih hle
    exact hm.append (step_forward hb (hm.stays hv hle) ha)
  | @back y l _ a ha ih =>
    have hle : l ≤ 1 := (le_add_of_nonneg_right (norm_nonneg a)).trans hl
    have hm := ih hle
    exact hm.append (step_backward hb (hm.stays hv hle) ha)

#print axioms Step.refl
#print axioms Step.append
#print axioms Step.stays
#print axioms short_chain

end Cyclic.Orders.Joint.Shear
end
