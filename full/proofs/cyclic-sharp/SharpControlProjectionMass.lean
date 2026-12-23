import SharpControlProjectionApprox
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! A Lipschitz test capturing half the squared projection mass. Only
the continuous-test characterization of the conditional average is used. -/
noncomputable section
namespace Cyclic.Sharp.Transfer
open MeasureTheory
open scoped NNReal ComplexConjugate
set_option autoImplicit false
variable {X Y : Type} [MeasurableSpace X] [MetricSpace Y] [CompactSpace Y]
  [MeasurableSpace Y] [BorelSpace Y] {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure ν]
  {η : ℝ} {f : X → ℂ} {g : Y → ℂ} {q : X → Y}

def Pairings (μ : Measure X) (ν : Measure Y) (q : X → Y) (f : X → ℂ) (g : Y → ℂ) : Prop :=
  ∀ h : Y → ℂ, Continuous h →
    (∫ x, f x * conj (h (q x)) ∂μ) = ∫ y, g y * conj (h y) ∂ν

omit [CompactSpace Y] [MetricSpace Y] [BorelSpace Y] in
lemma unit_integrable (hg : Measurable g) (hb : ∀ y, ‖g y‖ ≤ 1) :
    Integrable g ν :=
  (integrable_const (1:ℝ)).mono' hg.aestronglyMeasurable (Filter.Eventually.of_forall hb)

omit [CompactSpace Y] [MetricSpace Y] [BorelSpace Y] in
lemma pair_integrable {h : Y → ℂ} (hg : Measurable g) (hb : ∀ y, ‖g y‖ ≤ 1)
    (hh : Measurable h) (hk : ∀ y, ‖h y‖ ≤ 1) :
    Integrable (fun y => g y * conj (h y)) ν := by
  apply unit_integrable
  · exact hg.mul (Complex.continuous_conj.measurable.comp hh)
  intro y
  rw [norm_mul,Complex.norm_conj]
  exact mul_le_one₀ (hb y) (norm_nonneg _) (hk y)

lemma detect_mass (hg : Measurable g) (hb : ∀ y, ‖g y‖ ≤ 1) (hη : 0 < η)
    (hm : η ≤ ∫ y, ‖g y‖^2 ∂ν) :
    ∃ h : Y → ℂ, ∃ K : ℝ≥0, LipschitzWith K h ∧ (∀ y, ‖h y‖ ≤ 1) ∧
      η/2 ≤ ‖∫ y, g y * conj (h y) ∂ν‖ := by
  obtain ⟨h,K,hl,hb',he⟩ := bounded_integral_approx (μ := ν) hg hb (half_pos hη)
  refine ⟨h,K,hl,hb',?_⟩
  have hh := hl.continuous.measurable
  have hdiff (y : Y) :
      ‖g y * conj (g y) - g y * conj (h y)‖ ≤ ‖g y - h y‖ := by
    rw [← mul_sub,← map_sub,norm_mul,Complex.norm_conj]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb y)
  have hbound : ‖(∫ y, g y * conj (g y) ∂ν) - ∫ y, g y * conj (h y) ∂ν‖ ≤ η/2 := by
    rw [← integral_sub (pair_integrable hg hb hg hb) (pair_integrable hg hb hh hb')]
    apply (norm_integral_le_integral_norm _).trans
    exact (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
      ((unit_integrable hg hb).sub (unit_integrable hh hb')).norm
      (Filter.Eventually.of_forall hdiff)).trans he
  have hnorm : ‖∫ y, g y * conj (g y) ∂ν‖ = ∫ y, ‖g y‖^2 ∂ν := by
    simp only [Complex.mul_conj,Complex.normSq_eq_norm_sq,integral_complex_ofReal,
      Complex.norm_real,Real.norm_of_nonneg (hη.le.trans hm)]
  have ht := norm_le_norm_sub_add (∫ y, g y * conj (g y) ∂ν)
    (∫ y, g y * conj (h y) ∂ν)
  linarith

theorem Pairings.lipschitz_test (hp : Pairings μ ν q f g)
    (hg : Measurable g) (hb : ∀ y, ‖g y‖ ≤ 1) (hη : 0 < η)
    (hm : η ≤ ∫ y, ‖g y‖^2 ∂ν) :
    ∃ h : Y → ℂ, ∃ K : ℝ≥0, LipschitzWith K h ∧ (∀ y, ‖h y‖ ≤ 1) ∧
      η/2 ≤ ‖∫ x, f x * conj (h (q x)) ∂μ‖ := by
  obtain ⟨h,K,hl,hb',he⟩ := detect_mass hg hb hη hm
  exact ⟨h,K,hl,hb',by rw [hp h hl.continuous];exact he⟩

#print axioms detect_mass
#print axioms Pairings.lipschitz_test
end Cyclic.Sharp.Transfer
