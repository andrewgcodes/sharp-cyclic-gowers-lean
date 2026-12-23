import OrdersShearAxis

/-! Each axis is a one-parameter subgroup. Within the
translation axes and within the shear axes all pairs
commute, leaving just the mixed case for height estimates. -/
noncomputable section
namespace Cyclic.Orders.Joint.Shear
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {k r i j n A : ℕ}
open ArrayLift (Layer profile)
open Nil (Vec)
open Nil (axis)


theorem atom_add (a : Slot k r) (s t : ℝ) :
    atom a s * atom a t = atom a (s+t) := by
  cases a with
  | inl u =>
    apply State.ext
    · rw [base_mul,travel_base,travel_base,travel_base]
      funext j i
      simp only [Pi.add_apply,travel]
      split <;> simp
    rw [poly_mul,travel_poly,travel_poly,travel_poly,shift_null,add_zero]
  | inr u =>
    apply State.ext
    · rw [base_mul,term_base,term_base,term_base,add_zero]
    rw [poly_mul,term_base,shift_zero,term_poly,term_poly,term_poly]
    funext b
    simp only [Pi.add_apply,term]
    split <;> simp [add_comm]

theorem join_axis (k r : ℕ) (a : Fin (dim k r)) (s t : ℝ) :
    join k r (axis a s) (axis a t) = axis a (s+t) := by
  apply (pack k r).symm.injective
  rw [unpack_join]
  simpa only [atom,key,Equiv.symm_apply_apply] using atom_add (order k r a) s t

theorem travel_comm (a b : Fin k × Fin r) (s t : ℝ) :
    atom (.inl a) s * atom (.inl b) t = atom (.inl b) t * atom (.inl a) s := by
  apply State.ext
  · exact add_comm _ _
  simp only [poly_mul,travel_poly,shift_null]

theorem term_comm (a b : Faces k r 1) (s t : ℝ) :
    atom (.inr a) s * atom (.inr b) t = atom (.inr b) t * atom (.inr a) s := by
  apply State.ext
  · exact add_comm _ _
  simp only [poly_mul,term_base,shift_zero,add_comm]

#print axioms atom_add
#print axioms join_axis
#print axioms travel_comm
#print axioms term_comm

end Cyclic.Orders.Joint.Shear
end
