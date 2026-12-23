import OrdersArrayLiftInCoordinates

/-! One point of the coefficient model represents an
entire family of conjugates. Products and powers agree at
every real site, hence in the ordered coordinates. -/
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


def conjugateMap (h : Closed G m) (hX : Filtered G.w 0 X) (x : Vec d) :=
  inCoordinates h (twisted_family hX x)

theorem project_conjugate (h : Closed G m) (hX : Filtered G.w 0 X) (x : Vec d)
    (z : Sample m) : projectAt G m h z (conjugateMap h hX x) = twisted G X x z :=
  project_inCoordinates h (twisted_family hX x) z

theorem conjugate_mul (h : Closed G m) (hX : Filtered G.w 0 X) (x y : Vec d) :
    conjugateMap h hX (G.mul x y) =
      (raw G m h).model.mul (conjugateMap h hX x) (conjugateMap h hX y) := by
  apply project_ext h
  intro z
  rw [project_mul,project_conjugate,project_conjugate,project_conjugate,twisted_mul]

lemma conjugate_zero (h : Closed G m) (hX : Filtered G.w 0 X) :
    conjugateMap h hX 0 = 0 := by
  apply project_ext h
  intro z
  rw [project_zero,project_conjugate,twisted,G.zero_mul,G.inv_mul]

theorem conjugate_pow (h : Closed G m) (hX : Filtered G.w 0 X) (x : Vec d)
    (k : ℕ) : conjugateMap h hX (G.pow x k) =
      (raw G m h).model.pow (conjugateMap h hX x) k := by
  induction k with
  | zero => rw [Model.pow_zero,Model.pow_zero,conjugate_zero]
  | succ k ih => rw [Model.pow_succ,Model.pow_succ,conjugate_mul,ih]

#print axioms project_conjugate
#print axioms conjugate_mul
#print axioms conjugate_zero
#print axioms conjugate_pow

end Cyclic.Orders.Joint.ArrayLift
end
