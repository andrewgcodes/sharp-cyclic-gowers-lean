import OrdersShearSingle

/-! Swapping a shear and a translation inserts at most
one new shear. Its variable has been erased, so it is fixed
by the same translation. -/
noncomputable section
namespace Cyclic.Orders.Joint.Shear
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {k r i j n A : ℕ}
open ArrayLift (Layer profile)
open Nil (Vec)
open Nil (axis)
variable {a : Faces k r 1} {u : Fin k × Fin r}


lemma erased_proper (ha : a.val u.1 = some u.2) :
    1 ≤ blanks (eraseAt a.val u.1) := by
  have ht : entry (travel u 1) a.val (eraseAt a.val u.1) ≠ 0 := by
    rw [entry_erased ha]
    norm_num
  exact a.property.trans (entry_lt ht (Ne.symm (erased_ne ha))).le

lemma commute_unused (ha : a.val u.1 ≠ some u.2) (s t : ℝ) :
    atom (.inr a) s * atom (.inl u) t = atom (.inl u) t * atom (.inr a) s := by
  apply State.ext
  · exact add_comm _ _
  simp only [poly_mul,travel_base,travel_poly,term_base,term_poly,
    shift_unused ha,shift_null,add_zero,zero_add]

theorem swap_used (ha : a.val u.1 = some u.2) (s t : ℝ) :
    atom (.inr a) s * atom (.inl u) t =
      atom (.inr ⟨eraseAt a.val u.1,erased_proper ha⟩) (s*t) *
        (atom (.inl u) t * atom (.inr a) s) := by
  have hz : eraseAt a.val u.1 u.1 ≠ some u.2 := by rw [erased_self]; simp
  apply State.ext
  · simp only [base_mul,term_base,zero_add,add_zero]
  simp only [poly_mul,base_mul,travel_base,travel_poly,term_base,term_poly,
    shift_null,add_zero,zero_add]
  rw [shift_used ha,shift_unused hz]

lemma atom_zero (a : Slot k r) : atom a 0 = 1 := by
  have he : atom a 0 * atom a 0 = atom a 0 * 1 := by rw [atom_add,zero_add,mul_one]
  exact mul_left_cancel he

theorem swap_reverse (ha : a.val u.1 = some u.2) (s t : ℝ) :
    atom (.inl u) s * atom (.inr a) t =
      atom (.inr ⟨eraseAt a.val u.1,erased_proper ha⟩) (-(s*t)) *
        (atom (.inr a) t * atom (.inl u) s) := by
  rw [swap_used ha t s,← mul_assoc,atom_add,mul_comm t s,neg_add_cancel,atom_zero,one_mul]

#print axioms erased_proper
#print axioms commute_unused
#print axioms swap_used
#print axioms atom_zero
#print axioms swap_reverse

end Cyclic.Orders.Joint.Shear
end
