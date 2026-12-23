import OrdersShearRealization

/-! Integral polynomial substitutions commute with the
finite collection algorithm. In particular every coordinate
of the raw encoding has an integer formula. -/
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


def VectorForm (P : Vec d → Vec d → Vec d) :=
  ∀ i, IntForm (fun x y => P x y i)

lemma substitute {f : Vec d → Vec d → ℝ} (hf : IntForm f)
    (hp : VectorForm P) (hq : VectorForm Q) :
    IntForm (fun x y => f (P x y) (Q x y)) := by
  induction hf with
  | left a => exact hp a
  | right a => exact hq a
  | const c => exact IntForm.const c
  | add _ _ ih ig => exact ih.add ig
  | mul _ _ ih ig => exact ih.mul ig

lemma form_zero : VectorForm (fun _ _ : Vec d => (0 : Vec d)) := by
  intro i
  simpa only [Int.cast_zero,Pi.zero_apply] using IntForm.const (d:=d) 0

lemma form_axis (hp : VectorForm P) (i : Fin d) :
    VectorForm (fun x y => axis i (P x y i)) := by
  intro j
  by_cases h : j = i
  · subst j
    simp only [Nil.axis_self]
    exact hp i
  simp only [axis,if_neg h]
  exact form_zero (d:=d) j

lemma form_mul (h : VectorForm R.mul) (hp : VectorForm P) (hq : VectorForm Q) :
    VectorForm (fun x y => R.mul (P x y) (Q x y)) :=
  fun i => substitute (h i) hp hq

theorem form_encode (h : VectorForm R.mul) (hp : VectorForm P) :
    VectorForm (fun x y => R.encode (P x y)) := by
  suffices ∀ j : ℕ, VectorForm (fun x y => R.collect (P x y) j) from this d
  intro j
  induction j with
  | zero => exact form_zero
  | succ j ih =>
    by_cases hj : j < d
    · simp only [Nil.Raw.collect,dif_pos hj]
      exact form_mul h ih (form_axis hp ⟨j,hj⟩)
    simp only [Nil.Raw.collect,dif_neg hj]
    exact ih

#print axioms substitute
#print axioms form_zero
#print axioms form_axis
#print axioms form_mul
#print axioms form_encode

end Cyclic.Orders.Joint.Shear
end
