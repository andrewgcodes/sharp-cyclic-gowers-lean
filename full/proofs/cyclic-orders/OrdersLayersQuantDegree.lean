import OrdersLayersQuantBox
import OrdersShortRawModel

/-! The raw product, both chart changes, the ordered product, and
its inverse have degree at most the step on every affine line. -/
noncomputable section
namespace Cyclic.Orders.Nil.Raw
open LineBound
set_option autoImplicit false
variable {d k : ℕ} (R : Raw d)

private lemma line (x v : Vec d) (i : Fin d) :
    realCurve.deg (R.w i) (fun t : ℝ => (x + t • v) i) := by
  have h : realCurve.deg (R.w i) (fun t : ℝ => t * v i) := by
    simpa only [id_eq,mul_comm (v i)] using
      realCurve.mono (R.positive i) (realCurve.scale (v i) realCurve_id)
  exact realCurve.add (realCurve.mono (Nat.zero_le _) (realCurve.const (x i))) h

theorem mul_poly (hs : R.step = k) : Poly k (fun z : Vec d × Vec d => R.mul z.1 z.2) := by
  intro x v i
  have h := WMap.prod (R := R) WMap.fst WMap.snd i
  exact realCurve.mono ((R.degree i).trans_eq hs)
    (h.grading realCurve (x := fun t : ℝ => x.1 + t • v.1) (y := fun t : ℝ => x.2 + t • v.2)
      (R.line _ _) (R.line _ _))

theorem encode_poly (hs : R.step = k) : Poly k R.encode := by
  intro x v i
  exact realCurve.mono ((R.degree i).trans_eq hs)
    (R.encode_deg realCurve (p := fun t : ℝ => x + t • v) (R.line x v) i)

theorem decode_poly (hs : R.step = k) : Poly k R.decode := by
  intro x v i
  exact realCurve.mono ((R.degree i).trans_eq hs)
    (R.decode_deg realCurve (p := fun t : ℝ => x + t • v) (R.line x v) i)

theorem op_poly (hs : R.step = k) : Poly k (fun z : Vec d × Vec d => R.model.mul z.1 z.2) := by
  intro x v i
  exact realCurve.mono ((R.degree i).trans_eq hs)
    ((R.op_word i).grading realCurve (x := fun t : ℝ => x.1 + t • v.1)
      (y := fun t : ℝ => x.2 + t • v.2) (R.line _ _) (R.line _ _))

theorem inv_poly (hs : R.step = k) : Poly k R.model.inv := by
  intro x v i
  exact realCurve.mono ((R.degree i).trans_eq hs)
    (PolynomialOps.inv realCurve (G := R.model) (p := fun t : ℝ => x + t • v) (R.line x v) i)

#print axioms mul_poly
#print axioms op_poly
#print axioms inv_poly
end Cyclic.Orders.Nil.Raw
end
