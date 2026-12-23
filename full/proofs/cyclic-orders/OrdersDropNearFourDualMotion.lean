import OrdersDropNearFourDualEnergy
import SharpCoordModeShift

noncomputable section
namespace Cyclic.Orders.NearFour.Metric.Dual
open Finset MeasureTheory Module UnitAddTorus Denom.Scalar
open Sharp (Torus haar Z)
open Filter
open scoped Classical BigOperators RealInnerProductSpace Topology ComplexConjugate
set_option autoImplicit false
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {d : ℕ} {R r δ : ℝ}
local instance hHaarMotion (d : ℕ) : Measure.IsAddHaarMeasure (haar d) :=
  Measure.pi.isAddHaarMeasure _

variable (A : Chart E d R) (X : E →ₗ[ℝ] ℝ)

def motion (r : ℝ) (h : E) (t : Torus d) :=
  tent A X r (A.q h+t) - phase (X h) * tent A X r t

lemma local_cost (hs : r+δ ≤ R/4) (hd : 0 < δ) (t : Torus d) {h : E} (hh : ‖h‖ ≤ R/4) :
    δ^2 * ‖motion A X r h t‖^2 ≤ ‖h‖^2 *
      (‖tent A X (r+δ) (A.q h+t)‖^2 + ‖tent A X (r+δ) t‖^2) := by
  have hr : r ≤ R/2 := by linarith [A.pos]
  by_cases he : motion A X r h t = 0
  · rw [he,norm_zero,zero_pow (by decide),mul_zero]; positivity
  have h₁ : ‖motion A X r h t‖ ≤ ‖h‖ := by
    rw [motion,add_comm (A.q h)]
    exact distance A X (by linarith) _ hh
  rw [mul_comm (δ^2)]
  refine mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h₁ _) ?_ (sq_nonneg _) (sq_nonneg _)
  by_cases ht : tent A X r t = 0
  · have hm : tent A X r (A.q h+t) ≠ 0 := by simpa [motion,ht] using he
    exact (pow_le_pow_left₀ hd.le (thick A X hr hm δ) 2).trans
      (le_add_of_nonneg_right (sq_nonneg _))
  · exact (pow_le_pow_left₀ hd.le (thick A X hr ht δ) 2).trans
      (le_add_of_nonneg_left (sq_nonneg _))

variable [FiniteDimensional ℝ E]
lemma continuous_motion (hr : r ≤ R/4) (h : E) : Continuous (motion A X r h) :=
  ((continuous_tent A X hr).comp (continuous_const.add continuous_id)).sub
    (continuous_const.mul (continuous_tent A X hr))

lemma motion_energy (hs : r+δ ≤ R/4) (hd : 0 < δ)
    (he : energy A X (r+δ) ≤ 2*energy A X r)
    {h : E} (hh : ‖h‖ ≤ R/4) :
    δ^2 * (∫ t, ‖motion A X r h t‖^2 ∂haar d) ≤ 4*‖h‖^2*energy A X r := by
  have hc := (continuous_tent A X hs).norm.pow 2
  have hm := ((continuous_motion A X (by linarith : r ≤ R/4) h).norm.pow 2)
  have h₁ := hm.integrable_of_hasCompactSupport (μ:=haar d) (.of_compactSpace _)
  have h₂ := hc.integrable_of_hasCompactSupport (μ:=haar d) (.of_compactSpace _)
  have h₃ := (hc.comp ((continuous_const (y:=A.q h)).add continuous_id)).integrable_of_hasCompactSupport
    (μ:=haar d) (.of_compactSpace _)
  have hu := integral_mono (h₁.const_mul (δ^2)) ((h₃.add h₂).const_mul (‖h‖^2))
    (fun t => local_cost A X hs hd t hh)
  rw [integral_const_mul,integral_const_mul,integral_add' h₃ h₂] at hu
  have h₄ := integral_add_left_eq_self (μ:=haar d) (fun t => ‖tent A X (r+δ) t‖^2) (A.q h)
  change δ^2 * (∫ t, ‖motion A X r h t‖^2 ∂haar d) ≤ ‖h‖^2 *
    ((∫ t, ‖tent A X (r+δ) (A.q h+t)‖^2 ∂haar d)+energy A X (r+δ)) at hu
  rw [h₄] at hu
  refine hu.trans ?_
  change ‖h‖^2 * (energy A X (r+δ)+energy A X (r+δ)) ≤ _
  linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg ‖h‖)]

lemma coeff_motion (hr : r ≤ R/4) (h : E) (m : Sharp.Z d) :
    mFourierCoeff (motion A X r h) m =
      (phase (A.mode m h) - phase (X h))*mFourierCoeff (tent A X r) m := by
  let f := tent A X r
  let g := fun t => f (A.q h+t)
  let u := fun t => phase (X h)*f t
  have hf : Continuous f := continuous_tent A X hr
  have hg : Continuous g := hf.comp (continuous_const.add continuous_id)
  have hu : Continuous u := continuous_const.mul hf
  change mFourierCoeff (g-u) m = _
  rw [Sharp.coeff_sub (hu.memLp_of_hasCompactSupport (.of_compactSpace _))
      (hg.memLp_of_hasCompactSupport (.of_compactSpace _)),sub_mul]
  have hg' : mFourierCoeff g m = phase (A.mode m h)*mFourierCoeff f m := by
    rw [← A.eval]; exact Sharp.Vertical.coeff_translate f m (A.q h)
  rw [hg']
  congr 1
  rw [Sharp.coeff_integral,Sharp.coeff_integral,←integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun t => mul_left_comm _ _ _)

lemma phase_dist {x y : ℝ} (h : |x-y| < 1/2) :
    |x-y| ≤ ‖phase x-phase y‖ := by
  have hz : round (x-y) = 0 := round_eq_zero_iff.mpr ⟨(abs_lt.mp h).1.le,(abs_lt.mp h).2⟩
  have he : ‖phase x - phase y‖ = ‖phase (x-y)-1‖ := by
    have h₁ : phase (x-y) * phase y = phase x := by rw [←phase_add,sub_add_cancel]
    calc
      _ = ‖(phase (x-y)-1)*phase y‖ := by rw [sub_mul,one_mul,h₁]
      _ = _ := by rw [norm_mul,norm_phase,mul_one]
  have h₁ := chord_lower (x-y)
  rw [hz,Int.cast_zero,sub_zero,←he] at h₁
  linarith [abs_nonneg (x-y)]

end Cyclic.Orders.NearFour.Metric.Dual
end
