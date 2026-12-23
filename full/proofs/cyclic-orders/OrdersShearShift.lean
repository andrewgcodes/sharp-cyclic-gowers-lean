import OrdersShearEntry

/-! Translate in every slot independently and sum over
all intermediate monomials. The resulting action on
coefficients is additive in the shift parameter. -/
noncomputable section
namespace Cyclic.Orders.Joint.Shear
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {k r i j n A : ℕ}


theorem entry_add (t u : Shifts k r) (a c : Address k r) :
    entry (t+u) a c = ∑ b : Address k r, entry t a b * entry u b c := by
  let g := fun j (b : Option (Fin r)) => piece (t j) (a j) b * piece (u j) b (c j)
  calc
    _ = ∏ j, ∑ b, g j b := prod_congr rfl fun j _ => piece_add _ _ _ _
    _ = ∑ b : Address k r, ∏ j, g j (b j) := Fintype.prod_sum g
    _ = _ := sum_congr rfl fun b _ => prod_mul_distrib

abbrev Coefficients (k r : ℕ) := Address k r → ℝ

def shift (t : Shifts k r) (P : Coefficients k r) : Coefficients k r :=
  fun b => ∑ a, P a * entry t a b

theorem shift_zero (P : Coefficients k r) : shift 0 P = P := by
  funext b
  simp [shift,entry_zero]

theorem shift_add (t u : Shifts k r) (P : Coefficients k r) :
    shift (t+u) P = shift u (shift t P) := by
  funext c
  simp only [shift,entry_add,mul_sum,sum_mul,mul_assoc]
  exact sum_comm

theorem shift_sum (t : Shifts k r) (P Q : Coefficients k r) :
    shift t (P+Q) = shift t P + shift t Q := by
  funext b
  simp only [shift,Pi.add_apply,add_mul,sum_add_distrib]

#print axioms entry_add
#print axioms shift_zero
#print axioms shift_add
#print axioms shift_sum

end Cyclic.Orders.Joint.Shear
end
