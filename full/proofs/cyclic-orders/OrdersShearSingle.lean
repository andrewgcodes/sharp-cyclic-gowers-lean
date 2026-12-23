import OrdersShearDeletion

/-! An elementary translation adds the deleted monomial
with the original coefficient times the shift parameter.
Absent variables give no correction. -/
noncomputable section
namespace Cyclic.Orders.Joint.Shear
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {k r i j n A : ℕ}
open ArrayLift (Layer profile)
open Nil (Vec)
open Nil (axis)
variable {a b : Address k r} {u : Fin k × Fin r} {t : ℝ}


theorem entry_erased (ha : a u.1 = some u.2) (t : ℝ) :
    entry (travel u t) a (eraseAt a u.1) = t := by
  rw [entry,prod_eq_single_of_mem u.1 (mem_univ _)]
  · rw [erased_self,ha,piece,travel,if_pos rfl]
  intro l _ hl
  rw [erased_other _ hl,piece_self]

lemma shift_term (x : Shifts k r) (a b : Address k r) (s : ℝ) :
    shift x (term a s) b = s * entry x a b := by
  rw [shift,sum_eq_single_of_mem a (mem_univ _)]
  · rw [term,if_pos rfl]
  intro c _ hc
  rw [term,if_neg hc,zero_mul]

theorem shift_unused (ha : a u.1 ≠ some u.2) (s t : ℝ) :
    shift (travel u t) (term a s) = term a s := by
  funext b
  rw [shift_term]
  by_cases he : b = a
  · subst b
    rw [entry_self,mul_one,term,if_pos rfl]
  have hh : entry (travel u t) a b = 0 := by
    by_contra hn
    exact ha (only_deletion hn he).1
  rw [hh,mul_zero,term,if_neg he]

theorem shift_used (ha : a u.1 = some u.2) (s t : ℝ) :
    shift (travel u t) (term a s) = term a s + term (eraseAt a u.1) (s*t) := by
  funext b
  rw [shift_term,Pi.add_apply]
  by_cases he : b = a
  · subst b
    simp only [entry_self,mul_one,term,if_true,if_neg (Ne.symm (erased_ne ha)),add_zero]
  by_cases hd : b = eraseAt a u.1
  · rw [term,if_neg he,zero_add,hd,entry_erased ha,term,if_pos rfl]
  have hh : entry (travel u t) a b = 0 := by
    by_contra hn
    exact hd (only_deletion hn he).2
  simp only [hh,mul_zero,term,if_neg he,if_neg hd,add_zero]

#print axioms entry_erased
#print axioms shift_term
#print axioms shift_unused
#print axioms shift_used

end Cyclic.Orders.Joint.Shear
end
