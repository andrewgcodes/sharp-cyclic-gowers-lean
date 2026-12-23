import SharpProjectionTest
import SharpPartnersConditional
import SharpShortReadout

/-! The invariant sigma-algebra on the original quotient gives the
energy conclusion for essentially bounded, Haar measurable inputs. -/
noncomputable section
namespace Cyclic.Sharp.Projection
open Coord MeasureTheory Transfer
open scoped Classical
set_option autoImplicit false

theorem measurable_mass :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {d : ℕ} (G : Model d) (δ : ℝ), 0 < δ → δ ≤ 1 →
      ∀ f : G.Space → ℂ, AEStronglyMeasurable f G.haar →
      (∀ᵐ x ∂G.haar, ‖f x‖ ≤ 1) → δ^16 ≤ ‖Regular.measFourth G f‖ →
      ∃ (D : ℕ) (P : Vec d → Prop), (D : ℝ) ≤ C * Real.logb 2 (2/δ)^2 ∧
        KernelModel G P D ∧ (δ/2)^C ≤ ∫ x, ‖G.haar[f | kernelSigma G P] x‖^2 ∂G.haar := by
  obtain ⟨c,hc,H⟩ := continuous
  let b := c*16^2
  refine ⟨exponent b,by unfold exponent;omega,?_⟩
  intro d G δ hδ hu f hf hb h
  obtain ⟨h₁,n,hn,hn',hs,ht⟩ := Control.Period.choose_scale hδ hu
  let η := eps (c*(16*n))/2
  let τ := min (δ^16/32) η
  obtain ⟨F,hF,he,he'⟩ := Regular.approx_fourth G hf hb
    (show 0 < τ by unfold τ η eps;positivity)
  have hlow : eps (16*n) ≤ ‖Regular.fourth G F‖ := by
    rw [mul_comm,Star.eps_multiple]
    have hx : eps n ≤ δ/2 := hs.trans (by linarith)
    have hy := pow_le_pow_left₀ (show 0 ≤ eps n by unfold eps;positivity) hx 16
    rw [div_pow] at hy
    have hz : τ ≤ δ^16/32 := min_le_left _ _
    linarith only [h,he',hy,hz,norm_sub_norm_le (Regular.measFourth G f)
      (Regular.fourth G F),show 0 ≤ δ^16 by positivity]
  obtain ⟨P,hP,J,hJ,hj,hi,hp⟩ := H (by omega) G F hF hlow
  have hm := approx_mass hf hb hJ hj hi F (he.trans (min_le_right _ _ : τ ≤ η))
    (le_trans (by unfold η;linarith : 2*η ≤ eps (c*(16*n))) hp)
  refine ⟨_,P,?_,hP,(corr_scale hδ hu ht b).trans (le_trans ?_ hm)⟩
  · refine le_trans ?_ (dim_scale h₁ hn' b)
    apply Nat.cast_le.mpr
    rw [mul_pow,← mul_assoc]
    unfold b
    omega
  · have hη : η = eps (c*(16*n)+1) := by
      unfold η eps
      rw [pow_succ,div_div]
    rw [hη,← Star.eps_multiple]
    apply Star.antitone_eps
    unfold b
    nlinarith only [hn,Nat.zero_le (c*n)]

#print axioms measurable_mass
end Cyclic.Sharp.Projection
end
