import SharpGowersOverlapDefs

/-! An integrable majorant for the square after one Cauchy–Schwarz. -/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal ComplexConjugate
namespace Cyclic.Sharp.Overlap
set_option autoImplicit false

variable {E : Type} [MeasurableSpace E] [AddCommGroup E] [MeasurableAdd₂ E]
variable {m : Measure E} {F : E → ℂ} {K : E → E → ℂ} {B : Set E}

section
variable {X : Type} [MeasurableSpace X] {μ : Measure X}
variable {u v : X → ℝ}

theorem cs (hu : Measurable u) (hv : Measurable v)
    (hu0 : ∀ x, 0 ≤ u x) (hv0 : ∀ x, 0 ≤ v x)
    (hi : Integrable (fun x => u x ^ 2) μ) (hj : Integrable (fun x => v x ^ 2) μ) :
    (∫ x, u x * v x ∂μ) ≤ Real.sqrt (∫ x, u x ^ 2 ∂μ) * Real.sqrt (∫ x, v x ^ 2 ∂μ) := by
  have pu := (memLp_two_iff_integrable_sq hu.aestronglyMeasurable).mpr hi
  have pv := (memLp_two_iff_integrable_sq hv.aestronglyMeasurable).mpr hj
  have ht := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
    (f := u) (g := v) (Eventually.of_forall hu0) (Eventually.of_forall hv0)
    (by norm_num; exact pu) (by norm_num; exact pv)
  simpa only [Real.rpow_two, Real.sqrt_eq_rpow] using ht

theorem weighted_cs (hu : Measurable u) (hv : Measurable v)
    (hu0 : ∀ x, 0 ≤ u x) (hv0 : ∀ x, 0 ≤ v x) (hi : Integrable u μ)
    (hj : Integrable (fun x => u x * (v x)^2) μ) :
    (∫ x, u x * v x ∂μ)^2 ≤ (∫ x, u x ∂μ) * (∫ x, u x * (v x)^2 ∂μ) := by
  have he (x) : Real.sqrt (u x) ^ 2 = u x := Real.sq_sqrt (hu0 _)
  have h := cs (μ := μ) hu.sqrt (hu.sqrt.mul hv) (fun _ => Real.sqrt_nonneg _)
    (fun x => mul_nonneg (Real.sqrt_nonneg _) (hv0 x))
    (by simpa only [he] using hi) (by simpa only [Pi.mul_apply,mul_pow,he] using hj)
  have hf (x) : Real.sqrt (u x) * (Real.sqrt (u x) * v x) = u x * v x := by
    rw [← mul_assoc, Real.mul_self_sqrt (hu0 _)]
  simp only [Pi.mul_apply,hf,mul_pow,he] at h
  apply le_trans (pow_le_pow_left₀ (integral_nonneg fun x => mul_nonneg (hu0 x) (hv0 x)) h 2)
  rw [mul_pow, Real.sq_sqrt (integral_nonneg hu0),
    Real.sq_sqrt (integral_nonneg fun x => mul_nonneg (hu0 x) (sq_nonneg _))]

end

variable {A G : E → ℂ}

def middle (G : E → ℂ) (q : E × E) (x : E) := ‖G (x+q.1)‖ * ‖G (x+q.2)‖

def major (A G : E → ℂ) (x : E) (q : E × E) := ‖A x‖ * middle G q x ^ 2

theorem middle_meas (hg : Measurable G) (q : E × E) : Measurable (middle G q) := by
  unfold middle
  fun_prop

omit [MeasurableAdd₂ E] [MeasurableSpace E] in
theorem middle_nn (G : E → ℂ) (q : E × E) (x : E) : 0 ≤ middle G q x :=
  mul_nonneg (norm_nonneg _) (norm_nonneg _)

omit [MeasurableAdd₂ E] [MeasurableSpace E] in
theorem middle_le (hg : ∀ x, ‖G x‖ ≤ 1) (q : E × E) (x : E) : middle G q x ≤ 1 :=
  mul_le_one₀ (hg _) (norm_nonneg _) (hg _)

theorem middle_integrable (ha : Integrable A m) (hg : Measurable G)
    (hb : ∀ x, ‖G x‖ ≤ 1) (q : E × E) :
    Integrable (fun x => ‖A x‖ * middle G q x) m := by
  apply ha.norm.mul_bdd (c := 1) (middle_meas hg q).aestronglyMeasurable
  exact Eventually.of_forall fun x => by
    rw [Real.norm_of_nonneg (middle_nn _ _ _)]
    exact middle_le hb _ _

theorem corners_integrable (ha : Integrable A m) (hg : Measurable G)
    (hb : ∀ x, ‖G x‖ ≤ 1) (q : E × E) : Integrable (corners A G q) m := by
  unfold corners
  refine ((ha.mul_bdd (c := 1) ?_ ?_).mul_bdd (c := 1) ?_ ?_).mul_bdd (c := 1) ?_ ?_
  · exact (show Measurable _ by fun_prop).aestronglyMeasurable
  · exact Eventually.of_forall fun _ => by rw [Complex.norm_conj]; exact hb _
  · exact (show Measurable _ by fun_prop).aestronglyMeasurable
  · exact Eventually.of_forall fun _ => by rw [Complex.norm_conj]; exact hb _
  · exact (show Measurable _ by fun_prop).aestronglyMeasurable
  · exact Eventually.of_forall fun _ => hb _

theorem raw_sq (hA : Measurable A) (ha : Integrable A m) (hg : Measurable G)
    (hb : ∀ x, ‖G x‖ ≤ 1) (q : E × E) :
    ‖raw m A G q‖^2 ≤ (∫ x, ‖A x‖ ∂m) * (∫ x, major A G x q ∂m) := by
  have he : ‖raw m A G q‖ ≤ ∫ x, ‖A x‖ * middle G q x ∂m := by
    apply le_trans (norm_integral_le_integral_norm _)
    apply integral_mono (corners_integrable ha hg hb q).norm (middle_integrable ha hg hb q)
    intro x
    simp only [corners, middle, norm_mul, Complex.norm_conj, ← mul_assoc]
    exact mul_le_of_le_one_right (by positivity) (hb _)
  apply (pow_le_pow_left₀ (norm_nonneg _) he 2).trans
  apply weighted_cs hA.norm (middle_meas hg q) (fun _ => norm_nonneg _) (middle_nn G q) ha.norm
  apply ha.norm.mul_bdd (c := 1) ((middle_meas hg q).pow_const 2).aestronglyMeasurable
  exact Eventually.of_forall fun x => by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (pow_le_pow_left₀ (middle_nn _ _ _) (middle_le hb _ _) 2).trans_eq (one_pow _)

#print axioms raw_sq
end Cyclic.Sharp.Overlap
