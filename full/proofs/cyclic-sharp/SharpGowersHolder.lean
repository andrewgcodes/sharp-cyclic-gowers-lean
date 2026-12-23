import SharpGowersTwistDefs
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! Generalized Hölder for nonnegative real functions, including zero
mass at any of the factors. -/

noncomputable section
open MeasureTheory Filter UnitAddTorus Finset
open scoped BigOperators ENNReal ComplexConjugate InnerProductSpace Matrix
namespace Cyclic.Sharp.Twist
set_option autoImplicit false

variable {X ι : Type} [MeasurableSpace X] {μ : Measure X} [Fintype ι]

theorem holder (F : ι → X → ℝ) (hf : ∀ i x, 0 ≤ F i x)
    (hi : ∀ i, Integrable (F i) μ) (p : ι → ℝ) (hp : ∑ i, p i = 1)
    (hn : ∀ i, 0 ≤ p i) (A : X → ℝ) (hA : ∀ x, 0 ≤ A x)
    (ha : ∀ x, A x ≤ ∏ i, (F i x)^(p i)) :
    (∫ x, A x ∂μ) ≤ ∏ i, (∫ x, F i x ∂μ)^(p i) := by
  have hnon (i) : 0 ≤ ∫ x, F i x ∂μ := integral_nonneg (hf i)
  have hprod : 0 ≤ ∏ i, (∫ x, F i x ∂μ)^(p i) :=
    prod_nonneg fun i _ => Real.rpow_nonneg (hnon i) _
  by_cases h : Integrable A μ
  · apply (ENNReal.ofReal_le_ofReal_iff hprod).mp
    rw [ofReal_integral_eq_lintegral_ofReal h (Eventually.of_forall hA),
      ENNReal.ofReal_prod_of_nonneg (fun i _ => Real.rpow_nonneg (hnon i) _)]
    have hh := ENNReal.lintegral_prod_norm_pow_le (μ := μ) univ
      (f := fun i x => ENNReal.ofReal (F i x))
      (fun i _ => (hi i).aemeasurable.ennreal_ofReal) hp (fun i _ => hn i)
    apply le_trans _ (hh.trans_eq ?_)
    · refine lintegral_mono fun x => ?_
      apply (ENNReal.ofReal_le_ofReal (ha x)).trans_eq
      rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => Real.rpow_nonneg (hf i x) _)]
      exact prod_congr rfl fun i _ => (ENNReal.ofReal_rpow_of_nonneg (hf i x) (hn i)).symm
    · refine prod_congr rfl fun i _ => ?_
      rw [← ofReal_integral_eq_lintegral_ofReal (hi i) (Eventually.of_forall (hf i)),
        ENNReal.ofReal_rpow_of_nonneg (hnon i) (hn i)]
  · rw [integral_undef h]
    exact hprod

theorem triple_holder (F G H : X → ℝ)
    (hF : ∀ x, 0 ≤ F x) (hG : ∀ x, 0 ≤ G x) (hH : ∀ x, 0 ≤ H x)
    (hiF : Integrable F μ) (hiG : Integrable G μ) (hiH : Integrable H μ)
    (A : X → ℝ) (hA : ∀ x, 0 ≤ A x)
    (ha : ∀ x, A x ≤ (F x)^((1:ℝ)/4) * (G x)^((3:ℝ)/8) * (H x)^((3:ℝ)/8)) :
    (∫ x, A x ∂μ) ≤ (∫ x, F x ∂μ)^((1:ℝ)/4) * (∫ x, G x ∂μ)^((3:ℝ)/8) *
      (∫ x, H x ∂μ)^((3:ℝ)/8) := by
  let Q := ![F,G,H]
  let p : Fin 3 → ℝ := ![1/4,3/8,3/8]
  have hn (i : Fin 3) : 0 ≤ p i := by fin_cases i <;> norm_num [p]
  have hsum : ∑ i, p i = 1 := by
    rw [Fin.sum_univ_three]
    change (1:ℝ)/4 + 3/8 + 3/8 = 1
    norm_num
  have hq (i : Fin 3) : ∀ x, 0 ≤ Q i x := by fin_cases i; exact hF; exact hG; exact hH
  have hi (i : Fin 3) : Integrable (Q i) μ := by fin_cases i; exact hiF; exact hiG; exact hiH
  have he (x) : A x ≤ ∏ i, (Q i x)^(p i) := by rw [Fin.prod_univ_three]; exact ha x
  have ht := holder Q hq hi p hsum hn A hA he
  rw [Fin.prod_univ_three] at ht
  exact ht

theorem split_power {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x^2 * y^2 = (x^((16:ℝ)/5) * y^((16:ℝ)/5))^((1:ℝ)/4) *
      (x^((16:ℝ)/5))^((3:ℝ)/8) * (y^((16:ℝ)/5))^((3:ℝ)/8) := by
  rw [Real.mul_rpow (by positivity) (by positivity)]
  rw [mul_right_comm ((x^((16:ℝ)/5)) ^ ((1:ℝ)/4))]
  simp only [← Real.rpow_mul hx,← Real.rpow_mul hy]
  rw [mul_assoc (x^(_ : ℝ) * _)]
  rw [← Real.rpow_add_of_nonneg hx (by norm_num) (by norm_num),
      ← Real.rpow_add_of_nonneg hy (by norm_num) (by norm_num)]
  norm_num

theorem fourth_power {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    (x^((1:ℝ)/4) * y^((3:ℝ)/8) * z^((3:ℝ)/8))^4 =
    x * y^((3:ℝ)/2) * z^((3:ℝ)/2) := by
  rw [mul_pow,mul_pow,← Real.rpow_mul_natCast hx,← Real.rpow_mul_natCast hy,
    ← Real.rpow_mul_natCast hz]
  norm_num

#print axioms holder
#print axioms triple_holder
end Cyclic.Sharp.Twist
