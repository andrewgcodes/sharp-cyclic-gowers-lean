import OrdersReturnLayerTable

/-! The fine vector has no height bound. It is used
only as a linear functional of the original lift, and
the identity with integer evaluation holds on actual inputs. -/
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


open NearFour.ShortGrid (mask)
open NearFour.Anchor (realZ)
open NearFour.Slope (Y)
open Joint.Scale (evaluate)
variable {G : Type} [AddCommGroup G] [Module ℝ G]

def contractLin (A : Vec r →ₗ[ℝ] Vec d) :
    Vec r →ₗ[ℝ] (Fin d → G) →ₗ[ℝ] G :=
  LinearMap.mk₂ ℝ (fun x y => ∑ i, A x i • y i)
    (by intros;simp only [map_add,Pi.add_apply,add_smul,sum_add_distrib])
    (by intros;simp only [map_smul,Pi.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum])
    (by intros;simp only [Pi.add_apply,smul_add,sum_add_distrib])
    (by intro a x y;simp only [Pi.smul_apply,Finset.smul_sum]
        exact sum_congr rfl fun i _ => smul_comm ..)

lemma contract_actual {x : Vec r} (A : Vec r →ₗ[ℝ] Vec d) {w : Fin d → ℤ}
    (he : ∀ i, (w i:ℝ) = A x i) (y : Fin d → G) :
    contractLin A x y = evaluate w y := by
  change (∑ i, A x i • y i) = ∑ i, w i • y i
  exact sum_congr rfl fun i _ => by rw [← he,Int.cast_smul_eq_zsmul]

variable {K C : ℕ} [NeZero p] {X : ZMod p → Vec d}

def shortRead (A : Joint.Chart.Data n K C X) : Vec d →ₗ[ℝ] Vec d :=
  mask A.axis C A.dual

def longRead (A : Joint.Chart.Data n K C X) : Vec d →ₗ[ℝ] Vec d :=
  A.dual - shortRead A

lemma read_fine (A : Joint.Chart.Data n K C X) (t : ZMod p) (y : Fin d → G) :
    contractLin (shortRead A) (X t) y = evaluate (A.fine t) y :=
  contract_actual _ (A.parts.readout t) y

lemma read_coarse (A : Joint.Chart.Data n K C X) (t : ZMod p) :
    realZ (A.coarse t) = longRead A (X t) := funext (A.parts.long t)

#print axioms read_fine
#print axioms read_coarse

end Cyclic.Orders.Joint.Response
end
