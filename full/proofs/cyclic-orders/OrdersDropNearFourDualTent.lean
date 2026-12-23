import OrdersCoefficientsNearFourRoundDefs
import SharpShortBessel
import OrdersShortNearFour
import Mathlib.Analysis.InnerProductSpace.Dual

/-! A twisted tent supported in an injectivity ball of a lattice torus. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Metric.Dual
open Finset MeasureTheory Module UnitAddTorus Denom.Scalar
open Sharp (Torus haar Z)
open Filter
open scoped Classical BigOperators RealInnerProductSpace Topology ComplexConjugate
set_option autoImplicit false
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {d : ℕ} {R r δ : ℝ}

structure Chart (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (d : ℕ) (R : ℝ) where
  q : E →+ Torus d
  quotient : Topology.IsQuotientMap q
  far : Far q R
  pos : 0 < R
  mode : Sharp.Z d → E →ₗ[ℝ] ℝ
  eval : ∀ m z, mFourier m (q z) = phase (mode m z)

variable (A : Chart E d R) (X : E →ₗ[ℝ] ℝ)

def tent (r : ℝ) (t : Torus d) : ℂ :=
  if h : ∃ z, A.q z = t ∧ ‖z‖ ≤ R/2 then
    (max (r-‖h.choose‖) 0:ℝ) * phase (X h.choose)
  else 0

lemma at_lift (r : ℝ) {z : E} (hz : ‖z‖ ≤ R/2) :
    tent A X r (A.q z) = (max (r-‖z‖) 0:ℝ) * phase (X z) := by
  have h : ∃ w, A.q w = A.q z ∧ ‖w‖ ≤ R/2 := ⟨z,rfl,hz⟩
  have he := A.far (h.choose-z) (by rw [map_sub,h.choose_spec.1,sub_self])
    ((norm_sub_le _ _).trans (by linarith [h.choose_spec.2]))
  rw [tent,dif_pos h,sub_eq_zero.mp he]

lemma active {t : Torus d} (h : tent A X r t ≠ 0) :
    ∃ z, A.q z = t ∧ ‖z‖ < r := by
  unfold tent at h
  split at h
  next he =>
    refine ⟨he.choose,he.choose_spec.1,?_⟩
    by_contra! hh
    rw [max_eq_right (sub_nonpos.mpr hh),Complex.ofReal_zero,zero_mul] at h
    exact h rfl
  next => exact (h rfl).elim

lemma norm_at (r : ℝ) {z : E} (hz : ‖z‖ ≤ R/2) :
    ‖tent A X r (A.q z)‖ = max (r-‖z‖) 0 := by
  rw [at_lift A X r hz,norm_mul,norm_phase,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (le_max_right _ _)]

lemma norm_le (hr : 0 ≤ r) (hs : r ≤ R/2) (t : Torus d) : ‖tent A X r t‖ ≤ r := by
  by_cases h : tent A X r t = 0
  · rwa [h,norm_zero]
  obtain ⟨z,rfl,hz⟩ := active A X h
  rw [norm_at A X _ (hz.le.trans hs)]
  exact max_le (sub_le_self _ (norm_nonneg _)) hr

lemma thick {t : Torus d} (hs : r ≤ R/2) (h : tent A X r t ≠ 0) (δ : ℝ) :
    δ ≤ ‖tent A X (r+δ) t‖ := by
  obtain ⟨z,rfl,hz⟩ := active A X h
  rw [norm_at A X _ (hz.le.trans hs)]
  exact le_max_of_le_left (by linarith)

lemma distance (hr : r ≤ R/4) (t : Torus d) {h : E} (hh : ‖h‖ ≤ R/4) :
    ‖tent A X r (t+A.q h) - phase (X h) * tent A X r t‖ ≤ ‖h‖ := by
  by_cases hz : tent A X r t = 0 ∧ tent A X r (t+A.q h) = 0
  · simpa only [hz.1,hz.2,mul_zero,sub_zero,norm_zero] using norm_nonneg h
  have hex : ∃ z, A.q z = t ∧ ‖z‖ ≤ R/2 ∧ ‖z+h‖ ≤ R/2 := by
    by_cases ht : tent A X r t = 0
    · obtain ⟨z,hz,hz'⟩ := active A X (show tent A X r (t+A.q h) ≠ 0 from fun e => hz ⟨ht,e⟩)
      exact ⟨z-h,by rw [map_sub,hz,add_sub_cancel_right],
        (norm_sub_le _ _).trans (by linarith),by rw [sub_add_cancel]; linarith [A.pos]⟩
    obtain ⟨z,e,he⟩ := active A X ht
    exact ⟨z,e,by linarith [A.pos],(norm_add_le _ _).trans (by linarith)⟩
  obtain ⟨z,rfl,hz,hzh⟩ := hex
  rw [←map_add,at_lift A X _ hzh,at_lift A X _ hz,map_add,phase_add,
    show phase (X h) * ((↑(max (r-‖z‖) 0):ℂ) * phase (X z)) =
      ↑(max (r-‖z‖) 0) * (phase (X z)*phase (X h)) by ring,←sub_mul,
    ←Complex.ofReal_sub,norm_mul,norm_mul,norm_phase,norm_phase,mul_one,mul_one,
    Complex.norm_real,Real.norm_eq_abs]
  rw [abs_le]
  have ha := norm_add_le z h
  have hb := norm_sub_le (z+h) h
  rw [add_sub_cancel_right] at hb
  constructor
  · rw [neg_le_sub_iff_le_add]
    linarith only [max_sub_max_le_max (r-‖z‖) 0 (r-‖z+h‖) 0,
      show max (r-‖z‖-(r-‖z+h‖)) (0-0) ≤ ‖h‖ from max_le (by linarith) (by simp)]
  · exact (max_sub_max_le_max _ _ _ _).trans (max_le (by linarith) (by simp))

variable [FiniteDimensional ℝ E]

lemma continuous_tent (hr : r ≤ R/4) : Continuous (tent A X r) := by
  rw [A.quotient.continuous_iff,continuous_iff_continuousAt]
  intro z
  have hcont : Continuous (fun w : E => phase (X (w-z)) * tent A X r (A.q z)) := by
    have hX := X.continuous_of_finiteDimensional
    unfold phase
    fun_prop
  have h₀ := hcont.continuousAt (x:=z)
  simp only [ContinuousAt,sub_self,map_zero,phase_zero,one_mul] at h₀
  have ht := (tendsto_iff_norm_sub_tendsto_zero.mp (show Tendsto (fun w : E => w) (𝓝 z) (𝓝 z) from tendsto_id)).add
    (tendsto_iff_norm_sub_tendsto_zero.mp h₀)
  rw [zero_add] at ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [_root_.Metric.ball_mem_nhds z (by linarith [A.pos] : 0 < R/4)] with w hw
  have hh : ‖w-z‖ ≤ R/4 := (show ‖w-z‖ < R/4 by
    simpa [_root_.Metric.mem_ball,dist_eq_norm] using hw).le
  have he := distance A X hr (A.q z) hh
  rw [map_sub,add_sub_cancel] at he
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add he le_rfl)

end Cyclic.Orders.NearFour.Metric.Dual
end
