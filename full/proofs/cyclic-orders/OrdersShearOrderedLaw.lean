import OrdersShearVectorForm

/-! The ordered coordinate change uses signed sums
and finitely many raw multiplications. Integrality of
coefficients therefore survives the inverse change as well. -/
noncomputable section
namespace Cyclic.Orders.Joint.Shear
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {k r i j n A : ℕ}
open ArrayLift (Layer profile)
open Nil (Vec)
open Nil (axis)
open ArrayLift (IntForm IntegerLaw)
variable {d : ℕ} {R : Nil.Raw d} {P Q : Vec d → Vec d → Vec d}


lemma form_add (hp : VectorForm P) (hq : VectorForm Q) :
    VectorForm (fun x y => P x y + Q x y) :=
  fun i => (hp i).add (hq i)

lemma form_sub (hp : VectorForm P) (hq : VectorForm Q) :
    VectorForm (fun x y => P x y - Q x y) := by
  intro i
  have ht := (hp i).add ((IntForm.const (-1)).mul (hq i))
  simpa only [Int.cast_neg,Int.cast_one,neg_one_mul,Pi.sub_apply,sub_eq_add_neg] using ht

theorem form_decode (h : VectorForm R.mul) (hp : VectorForm P) :
    VectorForm (fun x y => R.decode (P x y)) := by
  suffices ∀ j : ℕ, VectorForm (fun x y => R.iterate (P x y) j) from this R.step
  intro j
  induction j with
  | zero => exact form_zero
  | succ j ih =>
    exact form_add ih (form_sub hp (form_encode h ih))

theorem ordered_integer (h : VectorForm R.mul) : IntegerLaw R.model := by
  have hx : VectorForm (fun x _ : Vec d => x) := fun i => IntForm.left i
  have hy : VectorForm (fun _ y : Vec d => y) := fun i => IntForm.right i
  exact form_decode h (form_mul h (form_encode h hx) (form_encode h hy))

theorem integer_law (k r : ℕ) : IntegerLaw (raw k r).model :=
  ordered_integer (R:=raw k r) (fun i => (join_formula i).2)

#print axioms form_add
#print axioms form_sub
#print axioms form_decode
#print axioms ordered_integer
#print axioms integer_law

end Cyclic.Orders.Joint.Shear
end
