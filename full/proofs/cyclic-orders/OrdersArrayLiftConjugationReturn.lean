import OrdersArrayLiftConjugationMap

/-! One integer site detects an integral constant after
conjugation. The reverse direction uses integrality of the
ordinary coefficients, so every return time is preserved. -/
noncomputable section
namespace Cyclic.Orders.Joint.ArrayLift
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {d k m n i j A : ℕ} {w : Fin d → ℕ}
open Nil (Vec Model Cross)
open MvPolynomial
variable {G : Model d} {X Y : Sample m → Vec d}
variable {P Q : MvPolynomial (Fin m) ℝ}
variable {x : Vec d}


lemma twisted_reflect (hX : IntegerFamily X) {z : Sample m} (hz : Nil.integral z)
    (hx : Nil.integral (twisted G X x z)) : Nil.integral x := by
  have hi := hX.at_site hz
  have he := G.mul_integral (G.mul_integral hi hx) (G.inv_integral hi)
  rwa [twisted,G.mul_inv_cancel,G.mul_inv_cancel_right] at he

theorem conjugate_integral (h : Closed G m) (hl : IntegerLaw G)
    (hX : Filtered G.w 0 X) (hi : IntegerFamily X) (x : Vec d) :
    Nil.integral (conjugateMap h hX x) ↔ Nil.integral x := by
  constructor
  · intro hx
    have hz : Nil.integral (0 : Sample m) := Nil.integral_zero
    have he := project_integral G m h hz hx
    rw [project_conjugate] at he
    exact twisted_reflect hi hz he
  intro hx
  exact inCoordinates_integral h (twisted_family hX x) (twisted_integral hl hi hx)

theorem conjugate_return (h : Closed G m) (hl : IntegerLaw G)
    (hX : Filtered G.w 0 X) (hi : IntegerFamily X) (x : Vec d) (k : ℕ) :
    Nil.integral ((raw G m h).model.pow (conjugateMap h hX x) k) ↔
      Nil.integral (G.pow x k) := by
  rw [← conjugate_pow,conjugate_integral h hl hX hi]

#print axioms twisted_reflect
#print axioms conjugate_integral
#print axioms conjugate_return

end Cyclic.Orders.Joint.ArrayLift
end
