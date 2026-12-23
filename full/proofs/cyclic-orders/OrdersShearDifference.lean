import OrdersShearGroup

/-! The translation difference of any full tensor gives
a homomorphism into the proper shear group. The identity
holds for arbitrary real coefficients and shifts. -/
noncomputable section
namespace Cyclic.Orders.Joint.Shear
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {k r i j n A : ℕ}
variable {a b : Address k r} {t : Shifts k r} {P Q : Coefficients k r}


lemma base_mul (x y : State k r) : (x*y).base = x.base+y.base := rfl

lemma poly_mul (x y : State k r) :
    (x*y).poly = y.poly + shift y.base x.poly := rfl

def lift (P : Coefficients k r) (t : Shifts k r) : State k r :=
  ⟨t,shift t P-P,shift_difference t P⟩

lemma lift_zero (P : Coefficients k r) : lift P 0 = 1 := by
  apply State.ext
  · rfl
  change shift 0 P - P = 0
  rw [shift_zero,sub_self]

theorem lift_add (P : Coefficients k r) (t u : Shifts k r) :
    lift P (t+u) = lift P t * lift P u := by
  apply State.ext
  · rfl
  rw [poly_mul]
  change shift (t+u) P - P = shift u P - P + shift u (shift t P - P)
  rw [shift_sub,shift_add]
  abel

theorem lift_sub (P : Coefficients k r) (t u : Shifts k r) :
    lift P (t-u) = lift P t * (lift P u)⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq,← lift_add,sub_add_cancel]

#print axioms base_mul
#print axioms poly_mul
#print axioms lift_zero
#print axioms lift_add
#print axioms lift_sub

end Cyclic.Orders.Joint.Shear
end
