import SharpCoordDualAutocorr

/-! The mean second derivative is the fourth moment of the transform. -/
noncomputable section
namespace Cyclic.Sharp.Ext
open MeasureTheory UnitAddTorus Filter
open scoped Classical Matrix ComplexConjugate
set_option autoImplicit false
variable {m d : ℕ} {M : Matrix (Fin m) (Fin d) ℤ} {f : Ext M → ℂ}

lemma measurable_delta (hf : Measurable f) (h : Ext M) : Measurable (Gowers.delta h f) := by
  unfold Gowers.delta
  fun_prop

lemma delta_integrable (hf : Measurable f) (hi : Integrable f (μ M))
    (hb : ∀ x, ‖f x‖ ≤ 1) (h : Ext M) :
    Integrable (Gowers.delta h f) (μ M) := by
  apply hi.mono (measurable_delta hf h).aestronglyMeasurable
  refine Eventually.of_forall fun x => ?_
  simp only [Gowers.delta,norm_mul,Complex.norm_conj]
  exact mul_le_of_le_one_right (norm_nonneg _) (hb _)

lemma delta_comm (f : Ext M → ℂ) (h k x : Ext M) :
    Gowers.delta h (Gowers.delta k f) x = Gowers.delta k (Gowers.delta h f) x := by
  simp only [Gowers.delta,map_mul,Complex.conj_conj,add_right_comm x h k]
  ring

lemma integral_delta (f : Ext M → ℂ) (h : Ext M) :
    (∫ x, Gowers.delta h f x ∂μ M) = conj (autocorr f h) := by
  rw [autocorr,← integral_conj]
  simp only [map_mul,Complex.conj_conj,Gowers.delta]

@[simp] lemma hat_zero (f : Ext M → ℂ) : hat f 0 = ∫ x, f x ∂μ M := by simp [hat]

lemma row_square (hf : Measurable f) (hi : Integrable f (μ M)) :
    (∫ k, ∫ x, Gowers.delta k f x ∂μ M ∂μ M) =
      (↑(‖∫ x, f x ∂μ M‖^2) : ℂ) := by
  have he := hat_autocorr hf hi 0
  rw [hat_zero,hat_zero] at he
  simp only [integral_delta,integral_conj,he,Complex.conj_ofReal]

theorem fourth_row (hf : Measurable f) (hi : Integrable f (μ M)) (hb : ∀ x, ‖f x‖ ≤ 1)
    (h : Ext M) :
    (∫ k, ∫ x, Gowers.delta h (Gowers.delta k f) x ∂μ M ∂μ M) = (↑(‖autocorr f h‖^2) : ℂ) := by
  simp only [delta_comm f h]
  rw [row_square (measurable_delta hf h) (delta_integrable hf hi hb h),
    integral_delta,Complex.norm_conj]

theorem fourth (hf : Measurable f) (hi : Integrable f (μ M)) (hb : ∀ x, ‖f x‖ ≤ 1) :
    (∫ h, ∫ k, ∫ x, Gowers.delta h (Gowers.delta k f) x ∂μ M ∂μ M ∂μ M) =
      (↑(∫ ξ, ‖hat f ξ‖^4 ∂μ Mᵀ) : ℂ) := by
  simp only [fourth_row hf hi hb,integral_complex_ofReal,(fourth_moment hf hi hb).2]

theorem hat_fourth_integrable (hf : Measurable f) (hi : Integrable f (μ M)) (hb : ∀ x, ‖f x‖ ≤ 1) :
    Integrable (fun ξ => ‖hat f ξ‖^4) (μ Mᵀ) := (fourth_moment hf hi hb).1

#print axioms fourth
#print axioms hat_fourth_integrable
end Cyclic.Sharp.Ext
