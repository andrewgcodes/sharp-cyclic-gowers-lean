import OrdersPolarChannels

/-! Choose all coefficients linearly in the full
displacement by taking a right inverse on the image of the
observation map. No bound on the inverse is needed. -/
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



theorem simultaneous_coefficients (hz : extendsAll G Z) :
    ∃ P : Vec (G.S.q+G.S.width+G.m+1) →ₗ[ℝ] (Tri d × (Channel G → ℝ)),
      ∀ x, synthesis G Z (P x) = observe G (evaluateRows G x) := by
  let M := synthesis G Z
  have hr (x) : observe G (evaluateRows G x) ∈ LinearMap.range M :=
    (represents_all G Z).actual hz x
  let V := ((observe G).comp (evaluateRows G)).codRestrict (LinearMap.range M) hr
  obtain ⟨R,hR⟩ := M.rangeRestrict.exists_rightInverse_of_surjective M.range_rangeRestrict
  refine ⟨R.comp V,fun x => ?_⟩
  exact congrArg Subtype.val (LinearMap.congr_fun hR (V x))

theorem decompose_phase (hz : extendsAll G Z) :
    ∃ (T : Vec (G.S.q+G.S.width+G.m+1) →ₗ[ℝ] Tri d)
      (M : Channel G → Vec (G.S.q+G.S.width+G.m+1) →ₗ[ℝ] ℝ),
      ∀ h, G.T h → ∀ x,
      phase (G.S.openedAt G.H G.b ∘ (toSteps p).symm) G.u G.v (commonSlope 3) h x =
        average (Z ∘ h) (T x) + ∑ i, M i x * sweep G h (component G i) := by
  obtain ⟨P,hP⟩ := simultaneous_coefficients G Z hz
  let coeff := (LinearMap.snd ℝ (Tri d) (Channel G → ℝ)).comp P
  refine ⟨(LinearMap.fst ℝ (Tri d) (Channel G → ℝ)).comp P,
    fun i => (LinearMap.proj i).comp coeff,?_⟩
  intro h hh x
  rw [sweep_eval]
  have he := congrFun (hP x) (⟨h,hh⟩ : {h // G.T h})
  simp only [synthesis,LinearMap.coprod_apply,Pi.add_apply,Fintype.linearCombination_apply,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at he
  exact he.symm

#print axioms simultaneous_coefficients
#print axioms decompose_phase

end Cyclic.Orders.Joint.Polarize
end
