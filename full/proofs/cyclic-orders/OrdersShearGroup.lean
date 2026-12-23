import OrdersShearProper

/-! An element translates the input variables and adds
a polynomial with no full monomials. Composition shifts
the left polynomial by the right translation. -/
noncomputable section
namespace Cyclic.Orders.Joint.Shear
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {k r i j n A : ℕ}
variable {a b : Address k r} {t : Shifts k r} {P Q : Coefficients k r}


lemma shift_null (t : Shifts k r) : shift t 0 = 0 := by
  funext b
  simp [shift]

lemma shift_neg (t : Shifts k r) (P : Coefficients k r) :
    shift t (-P) = -shift t P := by
  funext b
  simp only [shift,Pi.neg_apply,neg_mul,sum_neg_distrib]

lemma shift_sub (t : Shifts k r) (P Q : Coefficients k r) :
    shift t (P-Q) = shift t P - shift t Q := by
  rw [sub_eq_add_neg,shift_sum,shift_neg,sub_eq_add_neg]

structure State (k r : ℕ) where
  base : Shifts k r
  poly : Coefficients k r
  valid : Proper poly

lemma State.ext {x y : State k r} (hb : x.base = y.base) (hp : x.poly = y.poly) :
    x = y := by
  cases x
  cases y
  dsimp only at hb hp
  cases hb
  cases hp
  rfl

def compose (x y : State k r) : State k r :=
  ⟨x.base+y.base,y.poly + shift y.base x.poly,y.valid.sum (x.valid.shifted _)⟩

def neutral (k r : ℕ) : State k r := ⟨0,0,fun _ _ => rfl⟩

def undo (x : State k r) : State k r :=
  ⟨-x.base,-shift (-x.base) x.poly,(x.valid.shifted _).negate⟩

lemma compose_assoc (x y z : State k r) :
    compose (compose x y) z = compose x (compose y z) := by
  apply State.ext
  · exact add_assoc _ _ _
  simp only [compose,shift_sum,shift_add,add_assoc]

lemma undo_compose (x : State k r) : compose (undo x) x = neutral k r := by
  apply State.ext
  · exact neg_add_cancel _
  simp only [compose,undo,neutral,shift_neg,← shift_add,neg_add_cancel,shift_zero,add_neg_cancel]

instance : Group (State k r) where
  mul := compose
  mul_assoc := compose_assoc
  one := neutral k r
  one_mul x := State.ext (zero_add _) (by
    change x.poly + shift x.base 0 = x.poly
    rw [shift_null,add_zero])
  mul_one x := State.ext (add_zero _) (by
    change 0 + shift 0 x.poly = x.poly
    rw [shift_zero,zero_add])
  inv := undo
  inv_mul_cancel := undo_compose

#print axioms shift_null
#print axioms shift_neg
#print axioms shift_sub
#print axioms State.ext
#print axioms compose_assoc
#print axioms undo_compose

end Cyclic.Orders.Joint.Shear
end
