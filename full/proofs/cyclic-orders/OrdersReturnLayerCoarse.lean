import OrdersReturnLayerAxes

/-! The constant coordinate and every coarse digit
are affine real functions of the same lift. No extra
height condition is needed on those functions. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open Cube (pr)
open NearFour (Vec Lifts BiAffine)
open TripleSlope (entry companion)
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p j k n m d r s l : ℕ} {E : Point (ZMod p) → Prop} {i : Fin 3}


variable [NeZero p] {X : ZMod p → Vec d} {K C : ℕ}
open NearFour.Anchor (realZ)
open Capacity (coordinate)

def collect (x y : Vec d) (i : Fin (1+d+d)) : ℝ :=
  Fin.append (Fin.append (fun _ : Fin 1 => (1:ℝ)) x) y i

def coarseRow (A : Joint.Chart.Data n K C X) (x : Vec d) :=
  collect 0 (longRead A x)

lemma coarse_eq (A : Joint.Chart.Data n K C X) (x : ZMod p) :
    realZ (coordinate A x False) = coarseRow A (X x) := by
  rw [coarseRow,← read_coarse]
  funext i
  change ((coordinate A x False i : ℤ) : ℝ) = _
  cases i using Fin.addCases with
  | left j =>
    cases j using Fin.addCases with
    | left j => simp [coordinate,Capacity.pack,collect]
    | right j =>
      simp only [coordinate,Capacity.pack,collect,Fin.append_left,Fin.append_right,
        if_false,Pi.zero_apply,Int.cast_zero]
  | right j =>
    simp only [coordinate,Capacity.pack,collect,Fin.append_right]
    rfl

lemma extend_coarse {G : Type} [AddCommGroup G] [Module ℝ G]
    (A : Joint.Chart.Data n K C X) (x : ZMod p) (y : G) (i : Fin (1+d+d)) :
    coordinate A x False i • y = coarseRow A (X x) i • y := by
  rw [← coarse_eq]
  exact (Int.cast_smul_eq_zsmul ℝ _ _).symm

#print axioms coarse_eq
#print axioms extend_coarse

end Cyclic.Orders.Joint.Response
end
