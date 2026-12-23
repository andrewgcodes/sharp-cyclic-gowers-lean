import SharpCoordDualParseval

/-! The transform of the autocorrelation. Fubini here requires two
copies of the L¹ norm since the extension need not be compact. -/
noncomputable section
namespace Cyclic.Sharp.Ext
open MeasureTheory UnitAddTorus Filter
open scoped Classical Matrix ComplexConjugate
set_option autoImplicit false
variable {m d : ℕ} {M : Matrix (Fin m) (Fin d) ℤ} {f : Ext M → ℂ}

lemma measurable_autocorr (hf : Measurable f) : Measurable (autocorr f) := by
  have h : Measurable (fun z : Ext M × Ext M => conj (f z.2) * f (z.2 + z.1)) := by fun_prop
  exact h.stronglyMeasurable.integral_prod_right.measurable

lemma shift_product_integrable (hi : Integrable f (μ M)) :
    Integrable (fun z : Ext M × Ext M => ‖f z.2‖ * ‖f (z.2 + z.1)‖) ((μ M).prod (μ M)) :=
  (measurePreserving_prod_add_swap _ _).integrable_comp_of_integrable (hi.norm.mul_prod hi.norm)

lemma ac_joint (hf : Measurable f) (hi : Integrable f (μ M)) :
    Integrable (fun z : Ext M × Ext M => conj (f z.2) * f (z.2 + z.1)) ((μ M).prod (μ M)) := by
  refine (shift_product_integrable hi).mono' (show Measurable _ by fun_prop).aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  simp only [norm_mul,Complex.norm_conj,le_refl]

lemma autocorr_integrable (hf : Measurable f) (hi : Integrable f (μ M)) :
    Integrable (autocorr f) (μ M) := (ac_joint hf hi).integral_prod_left

lemma norm_autocorr_le (hi : Integrable f (μ M)) (hb : ∀ x, ‖f x‖ ≤ 1) (h : Ext M) :
    ‖autocorr f h‖ ≤ ∫ x, ‖f x‖ ∂μ M := by
  apply (norm_integral_le_integral_norm _).trans
  refine integral_mono_of_nonneg (Eventually.of_forall fun x => norm_nonneg _)
    hi.norm (Eventually.of_forall fun x => ?_)
  simp only [norm_mul,Complex.norm_conj]
  exact mul_le_of_le_one_right (norm_nonneg _) (hb _)

lemma autocorr_sq_integrable (hf : Measurable f) (hi : Integrable f (μ M))
    (hb : ∀ x, ‖f x‖ ≤ 1) :
    Integrable (fun h => ‖autocorr f h‖^2) (μ M) := by
  simp only [sq]
  exact (autocorr_integrable hf hi).norm.mul_bdd (c := ∫ x, ‖f x‖ ∂μ M)
    (measurable_autocorr hf).norm.aestronglyMeasurable
    (Eventually.of_forall fun h => by simpa using norm_autocorr_le hi hb h)

lemma shift_char (ξ : Dual M) (x t : Ext M) :
    conj (char ξ t) = char ξ x * conj (char ξ (x+t)) := by
  rw [char_add,map_mul,← mul_assoc,char_mul_conj,one_mul]

lemma shift_hat (f : Ext M → ℂ) (ξ : Dual M) (x : Ext M) :
    (∫ t, conj (f x) * f (x+t) * conj (char ξ t) ∂μ M) =
      conj (f x * conj (char ξ x)) * hat f ξ := by
  rw [hat,← integral_add_left_eq_self (μ := μ M) (fun y => f y * conj (char ξ y)) x,
    ← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun t => ?_
  dsimp only
  rw [shift_char ξ x t,map_mul,Complex.conj_conj]
  ring

theorem hat_autocorr (hf : Measurable f) (hi : Integrable f (μ M)) (ξ : Dual M) :
    hat (autocorr f) ξ = ↑(‖hat f ξ‖^2) := by
  have hI : Integrable (Function.uncurry
      (fun t x => conj (f x) * f (x+t) * conj (char ξ t))) ((μ M).prod (μ M)) := by
    apply (ac_joint hf hi).mul_bdd (c := 1)
      (Complex.continuous_conj.measurable.comp ((measurable_char_apply ξ).comp
        measurable_fst)).aestronglyMeasurable
    exact Eventually.of_forall fun z => by simp
  rw [hat]
  simp only [autocorr,← integral_mul_const]
  rw [integral_integral_swap hI]
  simp only [shift_hat,integral_mul_const,integral_conj]
  change conj (hat f ξ) * hat f ξ = _
  rw [Complex.conj_mul',Complex.ofReal_pow]

theorem fourth_moment (hf : Measurable f) (hi : Integrable f (μ M)) (hb : ∀ x, ‖f x‖ ≤ 1) :
    Integrable (fun ξ => ‖hat f ξ‖^4) (μ Mᵀ) ∧
    (∫ ξ, ‖hat f ξ‖^4 ∂μ Mᵀ) = ∫ h, ‖autocorr f h‖^2 ∂μ M := by
  have h := parseval_integrable (measurable_autocorr hf) (autocorr_integrable hf hi)
    (autocorr_sq_integrable hf hi hb)
  simp only [hat_autocorr hf hi,Complex.norm_real,Real.norm_eq_abs,sq_abs,← pow_mul] at h
  exact h

#print axioms autocorr_integrable
#print axioms hat_autocorr
#print axioms fourth_moment
end Cyclic.Sharp.Ext
