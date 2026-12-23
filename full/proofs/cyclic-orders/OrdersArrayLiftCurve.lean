import OrdersArrayLiftGauge

/-! The degree of each live coefficient agrees with its
new weight. Decode in the ordered basis to obtain one
curve, then evaluate to recover every centered sample. -/
noncomputable section
namespace Cyclic.Orders.Joint.ArrayLift
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {d k m n i j A : ℕ} {w : Fin d → ℕ}
open Nil (Vec Model Cross)
open MvPolynomial
open Nil (curveGrading)
open Finsupp (degree)
variable {l : ℕ}
variable {X : ℤ × Sample m → Vec d}
variable (G : Model d)


def lifted (h : Closed G m) (hx : JointFamily G.w X) (hz : ∀ z, X (0,z) = 0)
    (x : ℤ) : Vec (dim G m) :=
  (raw G m h).decode (pack G m (pointAt G hx hz x))

theorem packed_curve (h : Closed G m) (hx : JointFamily G.w X)
    (hz : ∀ z, X (0,z) = 0) :
    (raw G m h).Curve (fun x => pack G m (pointAt G hx hz x)) := by
  intro a
  exact (pointAt_coordinate G hx hz (letter G m a)).2 (powers G m a)

theorem lifted_curve (h : Closed G m) (hx : JointFamily G.w X)
    (hz : ∀ z, X (0,z) = 0) : (raw G m h).model.Curve (lifted G h hx hz) :=
  (raw G m h).decode_curve (packed_curve G h hx hz)

theorem project_lifted (h : Closed G m) (hx : JointFamily G.w X)
    (hz : ∀ z, X (0,z) = 0) (x : ℤ) (z : Sample m) :
    projectAt G m h z (lifted G h hx hz x) = X (x,z) := by
  unfold projectAt lifted
  rw [Nil.Raw.encode_decode,value,Equiv.symm_apply_apply]
  exact G.ofVec.symm_apply_apply _

#print axioms packed_curve
#print axioms lifted_curve
#print axioms project_lifted

end Cyclic.Orders.Joint.ArrayLift
end
