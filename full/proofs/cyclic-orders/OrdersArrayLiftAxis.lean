import OrdersArrayLiftRaw

/-! A single coefficient vector evaluates to a single
original axis with the parameter multiplied by one
sample monomial. This includes repeated variables. -/
noncomputable section
namespace Cyclic.Orders.Joint.ArrayLift
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {d k n i j A : ℕ} {w : Fin d → ℕ}
open Nil (Vec Model Cross)
open MvPolynomial
variable (G : Model d) (m : ℕ)
open Nil (axis axis_self)


def letter (i : Fin (dim G m)) := (order G m i).val.1

def powers (i : Fin (dim G m)) := (order G m i).val.2

def factor (i : Fin (dim G m)) (z : Sample m) :=
  (powers G m i).prod fun a l => z a ^ l

lemma coordinate_axis (i : Fin (dim G m)) (t : ℝ) (a : Fin d) :
    coordinate G ((pack G m).symm (axis i t)) a =
      monomial (powers G m i) (if a = letter G m i then t else 0) := by
  have he : coordinate G ((pack G m).symm (axis i t)) a =
      rebuild G (fun u => axis i t (key G m u)) a :=
    coordinate_unique G _ _ _ (fun _ => rfl)
  rw [he,rebuild,sum_eq_single_of_mem (order G m i) (mem_indices G _)]
  · rw [key,Equiv.symm_apply_apply,axis_self]
    unfold letter powers
    by_cases h : a = (order G m i).val.1
    · rw [if_pos h.symm,if_pos h]
    rw [if_neg (Ne.symm h),if_neg h]
  intro u _ hu
  have hn : key G m u ≠ i := by
    intro h
    exact hu ((order G m).symm_apply_eq.mp h)
  simp [axis,hn]

theorem value_axis (i : Fin (dim G m)) (t : ℝ) (z : Sample m) :
    value G m (axis i t) z = axis (letter G m i) (t*factor G m i z) := by
  funext a
  rw [value,← coordinate_value,coordinate_axis,eval_monomial]
  by_cases ha : a = letter G m i <;> simp [axis,ha,factor]

theorem join_axis (i : Fin (dim G m)) (t u : ℝ) :
    join G m (axis i t) (axis i u) = axis i (t+u) := by
  apply value_ext G m
  intro z
  rw [value_join,value_axis,value_axis,value_axis,G.mul_axis,add_mul]

#print axioms coordinate_axis
#print axioms value_axis
#print axioms join_axis

end Cyclic.Orders.Joint.ArrayLift
end
