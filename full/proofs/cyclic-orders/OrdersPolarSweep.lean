import OrdersPolarSplit

/-! After evaluating a displacement the signed
phase in the measured graph is literally the linear sweep
of its original row. -/
noncomputable section
namespace Cyclic.Orders.Joint.Polarize
open Finset Gowers Cyclic.Orders.Flag Cyclic.Orders.Flag.Diag
open NearFour (Vec)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p r m : ℕ}
open NearFour (BiAffine)
variable {l s : ℕ}
open Response (Point MeasuredGraph toSteps)
open Response.TripleSlope (entry companion)
open Response.Refine (left right)
open NearFour (Freiman)
open NearFour.Exact (Tri Extends)
variable [Fact (Nat.Prime p)] [Tall.Scale] {A B C L t d : ℕ} {f : ZMod p → ℝ}
    (G : MeasuredGraph f A B C L t) (Z : ZMod p → Vec d)
open NearFour.Slope (Y)
open Response (Sheet SlopeRow contractLin)
open NearFour.Exact.KernelGrid (cast)
variable (W : Submodule ℝ (Point (ZMod p) → ℝ))
open Reclose (insertTop shear model)
open NearFour.Exact.Periods (dot dot_apply)


def evaluateRows : Vec (G.S.q+G.S.width+G.m+1) →ₗ[ℝ] (Point (ZMod p) → ℝ) where
  toFun x z := G.S.openedAt G.H G.b z x
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' _ _ := funext fun _ => map_smul _ _ _

lemma sweep_eval (h : X p 3) (x : Vec (G.S.q+G.S.width+G.m+1)) :
    phase (G.S.openedAt G.H G.b ∘ (toSteps p).symm) G.u G.v (commonSlope 3) h x =
      sweep G h (evaluateRows G x) := by
  change _ = ∑ j, alternating (fun w => G.S.openedAt G.H G.b
    ((toSteps p).symm (pointOn G h j w)) x)
  simp only [phase,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,alternating,
    Function.comp_apply]
  rfl

theorem rows_range (hz : extendsAll G Z) (hw : Contains G Z W) :
    LinearMap.range (evaluateRows G) ≤ W := by
  rintro _ ⟨x,rfl⟩
  exact hw.actual hz x

#print axioms sweep_eval
#print axioms rows_range

end Cyclic.Orders.Joint.Polarize
end
