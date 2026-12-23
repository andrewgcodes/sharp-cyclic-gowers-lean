import SharpCoordDualFourth

/-! Fubini and absolute bounds for the fourth moment. The three independent
vertices give the cube of the L¹ mass. -/
noncomputable section
namespace Cyclic.Sharp.Ext
open MeasureTheory UnitAddTorus Filter
open scoped Classical Matrix ComplexConjugate
set_option autoImplicit false
variable {m d : ℕ} {M : Matrix (Fin m) (Fin d) ℤ} {f : Ext M → ℂ}

def triple (f : Ext M → ℂ) (q : Ext M × Ext M) (x : Ext M) : ℝ :=
  ‖f x‖ * (‖f (x+q.1)‖ * ‖f (x+q.2)‖)

lemma triple_nonneg (f : Ext M → ℂ) (q : Ext M × Ext M) (x : Ext M) :
    0 ≤ triple f q x := by unfold triple; positivity

lemma triple_mass (f : Ext M → ℂ) (x : Ext M) :
    (∫ q, triple f q x ∂(μ M).prod (μ M)) = ‖f x‖ * (∫ y, ‖f y‖ ∂μ M)^2 := by
  unfold triple
  rw [integral_const_mul,integral_prod_mul (fun h => ‖f (x+h)‖) (fun k => ‖f (x+k)‖),
    integral_add_left_eq_self (fun y => ‖f y‖) x,sq]

lemma triple_integrable (hf : Measurable f) (hi : Integrable f (μ M)) :
    Integrable (Function.uncurry (triple f)) (((μ M).prod (μ M)).prod (μ M)) := by
  have hh : Measurable (Function.uncurry (triple f)) := by unfold Function.uncurry triple; fun_prop
  rw [integrable_prod_iff' hh.aestronglyMeasurable]
  constructor
  · refine Eventually.of_forall fun x => ?_
    exact ((hi.norm.comp_add_left x).mul_prod (hi.norm.comp_add_left x)).const_mul ‖f x‖
  · simp only [Function.uncurry,Real.norm_of_nonneg (triple_nonneg _ _ _),triple_mass]
    exact hi.norm.mul_const _

lemma delta_triple (hb : ∀ x, ‖f x‖ ≤ 1) (q : Ext M × Ext M) (x : Ext M) :
    ‖Gowers.delta q.1 (Gowers.delta q.2 f) x‖ ≤ triple f q x := by
  simp only [Gowers.delta,norm_mul,Complex.norm_conj,triple]
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (norm_nonneg _) (hb _)) (by positivity))
  exact le_of_eq (by ring)

theorem fourth_joint (hf : Measurable f) (hi : Integrable f (μ M)) (hb : ∀ x, ‖f x‖ ≤ 1) :
    Integrable (fun z : (Ext M × Ext M) × Ext M =>
      Gowers.delta z.1.1 (Gowers.delta z.1.2 f) z.2) (((μ M).prod (μ M)).prod (μ M)) := by
  refine (triple_integrable hf hi).mono' ?_ (Eventually.of_forall fun z => delta_triple hb z.1 z.2)
  exact (show Measurable _ by unfold Gowers.delta; fun_prop).aestronglyMeasurable

theorem fourth_integrable (hf : Measurable f) (hi : Integrable f (μ M)) (hb : ∀ x, ‖f x‖ ≤ 1) :
    Integrable (fun q : Ext M × Ext M =>
      ∫ x, Gowers.delta q.1 (Gowers.delta q.2 f) x ∂μ M) ((μ M).prod (μ M)) :=
  (fourth_joint hf hi hb).integral_prod_left

theorem fourth_prod (hf : Measurable f) (hi : Integrable f (μ M)) (hb : ∀ x, ‖f x‖ ≤ 1) :
    (∫ q : Ext M × Ext M, ∫ x, Gowers.delta q.1 (Gowers.delta q.2 f) x ∂μ M
      ∂(μ M).prod (μ M)) = (↑(∫ ξ, ‖hat f ξ‖^4 ∂μ Mᵀ) : ℂ) :=
  (integral_prod _ (fourth_integrable hf hi hb)).trans (fourth hf hi hb)

theorem fourth_majorant (hf : Measurable f) (hi : Integrable f (μ M)) (hb : ∀ x, ‖f x‖ ≤ 1) :
    (∫ z : (Ext M × Ext M) × Ext M, ‖Gowers.delta z.1.1 (Gowers.delta z.1.2 f) z.2‖
      ∂((μ M).prod (μ M)).prod (μ M)) ≤ (∫ x, ‖f x‖ ∂μ M)^3 := by
  apply (integral_mono (fourth_joint hf hi hb).norm (triple_integrable hf hi)
    (fun z => delta_triple hb z.1 z.2)).trans_eq
  rw [integral_prod_symm _ (triple_integrable hf hi)]
  simp only [Function.uncurry,triple_mass,integral_mul_const]
  ring

theorem fourth_abs_le (hf : Measurable f) (hi : Integrable f (μ M)) (hb : ∀ x, ‖f x‖ ≤ 1)
    (hm : (∫ x, ‖f x‖ ∂μ M) ≤ 1) :
    (∫ q : Ext M × Ext M, ∫ x, ‖Gowers.delta q.1 (Gowers.delta q.2 f) x‖ ∂μ M
      ∂(μ M).prod (μ M)) ≤ 1 := by
  apply (integral_prod _ (fourth_joint hf hi hb).norm).symm.le.trans
  exact (fourth_majorant hf hi hb).trans
    (pow_le_one₀ (integral_nonneg fun _ => norm_nonneg _) hm)

theorem fourth_norm_le (hf : Measurable f) (hi : Integrable f (μ M)) (hb : ∀ x, ‖f x‖ ≤ 1)
    (hm : (∫ x, ‖f x‖ ∂μ M) ≤ 1) :
    (∫ q : Ext M × Ext M, ‖∫ x, Gowers.delta q.1 (Gowers.delta q.2 f) x ∂μ M‖
      ∂(μ M).prod (μ M)) ≤ 1 :=
  (integral_mono (fourth_integrable hf hi hb).norm
    (fourth_joint hf hi hb).norm.integral_prod_left
    (fun _ => norm_integral_le_integral_norm _)).trans (fourth_abs_le hf hi hb hm)

theorem fourth_abs (hf : Measurable f) (hi : Integrable f (μ M)) (hb : ∀ x, ‖f x‖ ≤ 1)
    (hm : (∫ x, ‖f x‖ ∂μ M) ≤ 1) :
    (∫ x, ∫ h, ∫ k, ‖Gowers.delta h (Gowers.delta k f) x‖ ∂μ M ∂μ M ∂μ M) ≤ 1 := by
  have h := (fourth_joint hf hi hb).norm
  apply le_trans _ (fourth_abs_le hf hi hb hm)
  rw [← integral_prod _ h,integral_prod_symm _ h]
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards [h.prod_left_ae] with x hx
  exact (integral_prod _ hx).symm

#print axioms parseval
#print axioms fourth
#print axioms fourth_prod
#print axioms fourth_joint
#print axioms fourth_abs
#print axioms fourth_norm_le
end Cyclic.Sharp.Ext
