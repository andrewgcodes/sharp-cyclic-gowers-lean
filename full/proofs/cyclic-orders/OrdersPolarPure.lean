import OrdersPolarOrdinaryBase

/-! An arbitrary linear reading of the original
ordinary part is a sum of visible products. The proof keeps
the original array of slope coefficients. -/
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
variable (hz : extendsAll G Z)


def pureCoeff (i : Fin 3) (M : Y G.S.q →ₗ[ℝ] ℝ) (j : Fin G.S.d) (x : Point (ZMod p)) :=
  let R := G.S.slope i
  R.A (G.S.X (entry i x)) j *
    M (R.P.eval (R.lower.X (companion i x).1) (R.lower.Y (companion i x).2) j)

include hz in
lemma pureCoeff_plain (i : Fin 3) (M : Y G.S.q →ₗ[ℝ] ℝ) (j : Fin G.S.d) :
    pureCoeff G i M j ∈ plain G Z := by
  let R := G.S.slope i
  let Q := R.P.scalar (M.comp (LinearMap.proj j))
  have hu : Freiman (usedAt (G.D ∘ (toSteps p).symm) (left i)) R.lower.X :=
    from_sheet G.ordinary (left i) (some (i,true,false))
  have hv : Freiman (usedAt (G.D ∘ (toSteps p).symm) (right i)) R.lower.Y :=
    from_sheet G.ordinary (right i) (some (i,true,true))
  have hp := plain_product G Z i 0 ((LinearMap.proj j).comp R.A) Q hu hv hz (hz i 3) (hz i 4)
  simp only [zero_add,Q,MetricWord.BiForm.scalar_eval,LinearMap.comp_apply,
    LinearMap.proj_apply] at hp
  exact hp

lemma slope_eval (i : Fin 3) (M : Y G.S.q →ₗ[ℝ] ℝ) (x : Point (ZMod p)) :
    M ((G.S.slope i).ordinary G.S.X i x) =
      ((G.S.slope i).factor:ℝ) * ∑ j, pureCoeff G i M j x := by
  let R := G.S.slope i
  let v := R.P.eval (R.lower.X (companion i x).1) (R.lower.Y (companion i x).2)
  change M (R.factor • (∑ j, R.A (G.S.X (entry i x)) j • v j)) = _
  rw [map_nsmul,nsmul_eq_mul,map_sum]
  exact congrArg ((R.factor:ℝ) * ·) (sum_congr rfl (fun j _ => by rw [map_smul];rfl))

include hz in
theorem pure_plain (M : Y G.S.q →ₗ[ℝ] ℝ) :
    (fun x => M (G.S.pure x)) ∈ plain G Z := by
  simp only [Sheet.pure,map_sum,slope_eval]
  refine plain_total G Z (fun i x => ((G.S.slope i).factor:ℝ) * ∑ j, pureCoeff G i M j x) ?_
  intro i
  exact (plain G Z).smul_mem ((G.S.slope i).factor:ℝ)
    (plain_total G Z (pureCoeff G i M) (pureCoeff_plain G Z hz i M))

#print axioms pureCoeff_plain
#print axioms slope_eval
#print axioms pure_plain

end Cyclic.Orders.Joint.Polarize
end
