import SharpPartnersMeasureRestrict
import SharpPartnersMeasureHaar
import SharpPartnersQuad
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Function.ContinuousMapDense

noncomputable section
open MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace Cyclic.Sharp.Euclid
set_option autoImplicit false

namespace Approx
variable {d n : ℕ} {μ : Measure (E d)}

theorem density (hm : μ Set.univ ≤ 1) (ha : μ ≪ volume) :
    ∃ f : E d → ℝ, Measurable f ∧ Integrable f ∧ (∀ x, 0 ≤ f x) ∧ (∫ x, f x) ≤ 1 ∧
      volume.withDensity (fun x => ENNReal.ofReal (f x)) = μ := by
  let _ : IsFiniteMeasure μ := ⟨hm.trans_lt ENNReal.one_lt_top⟩
  let f := fun x => (μ.rnDeriv volume x).toReal
  have he : (fun x => ENNReal.ofReal (f x)) =ᵐ[volume] μ.rnDeriv volume := by
    filter_upwards [μ.rnDeriv_lt_top volume] with x hx
    exact ENNReal.ofReal_toReal hx.ne
  have hi : Integrable f := integrable_toReal_of_lintegral_ne_top
    (μ.measurable_rnDeriv _).aemeasurable ((Measure.lintegral_rnDeriv ha).trans_ne
      (measure_ne_top μ _))
  have hf (x) : 0 ≤ f x := ENNReal.toReal_nonneg
  refine ⟨f,(μ.measurable_rnDeriv _).ennreal_toReal,hi,hf,?_,
    (withDensity_congr_ae he).trans (μ.withDensity_rnDeriv_eq _ ha)⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf) hi.aestronglyMeasurable,
    lintegral_congr_ae he,Measure.lintegral_rnDeriv ha]
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top hm

lemma large_set {f g : E d → ℝ} (hi : Integrable f) (hg : Integrable g)
    (hμ : volume.withDensity (fun x => ENNReal.ofReal (f x)) = μ)
    (hs : MeasurableSet {x | f x ≤ 2*‖g x‖}) (he : (∫ x, ‖f x - g x‖) ≤ eps (n+4)) :
    μ {x | f x ≤ 2*‖g x‖}ᶜ ≤ ENNReal.ofReal (eps (n+3)) := by
  let S := {x | f x ≤ 2*‖g x‖}
  have h (x) : (Sᶜ.indicator (fun x => ENNReal.ofReal (f x))) x ≤
      ENNReal.ofReal (2*‖f x - g x‖) := by
    by_cases hx : x ∈ Sᶜ
    · rw [Set.indicator_of_mem hx]
      have ht : ¬ f x ≤ 2*‖g x‖ := hx
      apply ENNReal.ofReal_le_ofReal
      simp only [Real.norm_eq_abs] at ht ⊢
      linarith [le_abs_self (g x),le_abs_self (f x-g x)]
    · rw [Set.indicator_of_notMem hx]
      exact zero_le
  rw [← hμ,withDensity_apply _ hs.compl,← lintegral_indicator hs.compl]
  apply (lintegral_mono h).trans
  have ht : Integrable (fun x => ‖f x-g x‖) := (hi.sub hg).norm
  rw [← ofReal_integral_eq_lintegral_ofReal (ht.const_mul (2:ℝ))
    (ae_of_all _ (fun _ => by change (0:ℝ) ≤ 2*‖_‖; positivity)),integral_const_mul]
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  rw [eps,eps,pow_succ _ (n+3)]
  field_simp

theorem majorant (hm : μ Set.univ ≤ 1) (ha : μ ≪ volume) (n : ℕ) :
    ∃ (S : Set (E d)) (p : E d → ℝ), MeasurableSet S ∧ μ Sᶜ ≤ ENNReal.ofReal (eps (n+3)) ∧
      Continuous p ∧ HasCompactSupport p ∧ (∀ x, 0 ≤ p x) ∧ (∫ x, p x) ≤ 4 ∧
      μ.restrict S ≤ volume.withDensity (fun x => ENNReal.ofReal (p x)) := by
  obtain ⟨f,hf,hi,hf₀,hf₁,he⟩ := density hm ha
  have ht : 0 < eps (n+4) := by unfold eps; positivity
  obtain ⟨g,hg,hclose,hc,hg'⟩ := hi.exists_hasCompactSupport_integral_sub_le ht
  let p := fun x => 2*‖g x‖
  let S := {x | f x ≤ p x}
  have hp : Continuous p := continuous_const.mul hc.norm
  have hs : MeasurableSet S := measurableSet_le hf hp.measurable
  refine ⟨S,p,hs,large_set hi hg' he hs hclose,hp,
    HasCompactSupport.mul_left (f := fun _ => (2:ℝ)) hg.norm,
    fun _ => mul_nonneg (by norm_num) (norm_nonneg _),?_,?_⟩
  · have h₁ : (∫ x, ‖g x‖) ≤ ∫ x, f x + ‖f x-g x‖ := by
      apply integral_mono hg'.norm (hi.add (hi.sub hg').norm)
      intro x
      change ‖g x‖ ≤ f x + ‖f x-g x‖
      simpa only [sub_sub_cancel,Real.norm_eq_abs,abs_of_nonneg (hf₀ x)] using
        norm_sub_le (f x) (f x-g x)
    have hdiff : Integrable (fun x => ‖f x - g x‖) := (hi.sub hg').norm
    rw [integral_add hi hdiff] at h₁
    unfold p
    rw [integral_const_mul]
    have hl : eps (n+4) ≤ 1 := div_le_self zero_le_one (one_le_pow₀ (by norm_num))
    linarith
  · rw [← he,restrict_withDensity hs,← withDensity_indicator hs]
    apply withDensity_mono
    refine ae_of_all _ fun x => ?_
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]
      exact ENNReal.ofReal_le_ofReal hx
    · rw [Set.indicator_of_notMem hx]
      exact zero_le

#print axioms majorant
end Approx

end Cyclic.Sharp.Euclid
end
