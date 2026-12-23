import SharpDescentFibreRankDefs
import SharpCoordDual

/-! Absolute integrability over the noncompact directions and the
annihilating subtorus. The averaged square test is exactly the fourth
moment of the Fourier transform on the transposed extension. -/
noncomputable section
namespace Cyclic.Sharp.Fibre
open MeasureTheory UnitAddTorus
open scoped Classical Matrix ComplexConjugate
set_option autoImplicit false

variable {d m t s : ℕ} {M : Mat d m} {H : Torus t → Ext M → ℂ}
variable {j : Torus s →+ Torus t}

namespace Data
variable (h : Data H)
include h

lemma section_meas (z : Torus t) : Measurable (H z) :=
  h.meas.comp (measurable_prodMk_left (x := z))

lemma spec_meas (k : Z t) : Measurable (fun q => spec M H q k) := by
  have hm : Measurable (fun p : (Ext M × Ext M) × Torus t =>
      mFourier (-k) p.2 * S M H p.2 p.1) :=
    ((mFourier _).continuous.measurable.comp measurable_snd).mul
      (h.S_measurable.comp measurable_swap)
  simp only [spec,coeff_integral]
  exact Complex.continuous_re.measurable.comp
    (hm.stronglyMeasurable.integral_prod_right' (ν := haar t)).measurable

lemma norm_integral (z : Torus t) : (∫ x, ‖H z x‖ ∂Ext.μ M) ≤ 1 := by
  rw [Ext.integral_sum _ (h.integrable z).norm]
  apply le_trans (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ =>
    tsum_nonneg fun _ => norm_nonneg _) (integrable_const 1)
      (Filter.Eventually.of_forall (h.bound z)))
  simp

lemma row_integrable (z : Torus t) : Integrable (S M H z) ((Ext.μ M).prod (Ext.μ M)) :=
  Ext.fourth_integrable (h.section_meas z) (h.integrable z) (h.unit z)

lemma row_norm (z : Torus t) :
    (∫ q, ‖S M H z q‖ ∂(Ext.μ M).prod (Ext.μ M)) ≤ 1 :=
  Ext.fourth_norm_le (h.section_meas z) (h.integrable z) (h.unit z) (h.norm_integral z)

theorem restricted_integrable (hj : Measurable j) :
    Integrable (fun p : Torus s × Ext M × Ext M => S M H (j p.1) p.2)
      ((haar s).prod ((Ext.μ M).prod (Ext.μ M))) := by
  have hm : Measurable (fun p : Torus s × Ext M × Ext M => S M H (j p.1) p.2) :=
    h.S_measurable.comp ((hj.comp measurable_fst).prodMk measurable_snd)
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  refine ⟨Filter.Eventually.of_forall (fun z => h.row_integrable (j z)),?_⟩
  apply Integrable.of_bound hm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable 1
  apply Filter.Eventually.of_forall
  intro z
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  exact h.row_norm (j z)

theorem avgS_integrable (hj : Measurable j) :
    Integrable (avgS M H j) ((Ext.μ M).prod (Ext.μ M)) :=
  (h.restricted_integrable hj).integral_prod_right.re

lemma row_eq (z : Torus t) : (∫ q, S M H z q ∂(Ext.μ M).prod (Ext.μ M)) =
    ((∫ ξ, ‖Ext.hat (H z) ξ‖^4 ∂Ext.μ Mᵀ : ℝ):ℂ) :=
  Ext.fourth_prod (h.section_meas z) (h.integrable z) (h.unit z)

theorem avgS_eq_moment (hj : Measurable j) :
    (∫ q, avgS M H j q ∂(Ext.μ M).prod (Ext.μ M)) = moment M H j := by
  have hi := h.restricted_integrable hj
  apply (integral_re hi.integral_prod_right).trans
  rw [← integral_integral_swap (f := fun z q => S M H (j z) q) hi]
  simp only [h.row_eq,integral_complex_ofReal]
  rfl

end Data

lemma Spectrum.avgS_nonneg (h : Spectrum M H) (hj : Measurable j) (q : Ext M × Ext M) :
    0 ≤ avgS M H j q :=
  (h.nonneg q 0).trans (h.average j hj q 0 (by simp [mFourier_zero]))

#print axioms Data.spec_meas
#print axioms Data.restricted_integrable
#print axioms Data.avgS_eq_moment

end Cyclic.Sharp.Fibre
