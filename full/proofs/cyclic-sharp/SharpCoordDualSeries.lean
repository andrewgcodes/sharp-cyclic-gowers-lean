import SharpCoordDualChar
import SharpShortBessel

/-! Transform of the discrete fibre. Absolute summability allows the
Fourier coefficients of the resulting torus function to be read exactly. -/
noncomputable section
namespace Cyclic.Sharp.Ext
open MeasureTheory UnitAddTorus Filter
open scoped Classical Matrix ComplexConjugate
set_option autoImplicit false
variable {m : ℕ} {c : Z m → ℂ}

def series (c : Z m → ℂ) (θ : Torus m) : ℂ :=
  ∫ l, c l * conj (mFourier l θ) ∂Measure.count

lemma measurable_series (c : Z m → ℂ) : Measurable (series c) := by
  have h : Measurable (fun z : Torus m × Z m => c z.2 * conj (mFourier z.2 z.1)) :=
    measurable_from_prod_countable_left fun l => (show Measurable (fun _ : Torus m => c l) from measurable_const).mul
      (Complex.continuous_conj.measurable.comp (mFourier l).continuous.measurable)
  exact h.stronglyMeasurable.integral_prod_right.measurable

lemma series_memLp (c : Z m → ℂ) : MemLp (series c) 2 (haar m) := by
  refine MemLp.of_bound (measurable_series c).aestronglyMeasurable
    (∫ l, ‖c l‖ ∂Measure.count) (Eventually.of_forall fun θ => ?_)
  apply (norm_integral_le_integral_norm _).trans
  simp only [norm_mul,Complex.norm_conj,Twist.m_norm,mul_one,le_refl]

lemma series_coeff (hi : Integrable c Measure.count) (k : Z m) :
    mFourierCoeff (series c) k = c (-k) := by
  let F := fun (θ : Torus m) (l : Z m) => mFourier (-k) θ * (c l * conj (mFourier l θ))
  have hF : Measurable (Function.uncurry F) := by
    apply measurable_from_prod_countable_left
    intro l
    exact (mFourier (-k)).continuous.measurable.mul ((show Measurable (fun _ : Torus m => c l) from measurable_const).mul
      (Complex.continuous_conj.measurable.comp (mFourier l).continuous.measurable))
  have hI : Integrable (Function.uncurry F) ((haar m).prod Measure.count) := by
    apply ((integrable_const (μ := haar m) (1:ℝ)).mul_prod hi.norm).mono'
      hF.aestronglyMeasurable
    exact Eventually.of_forall fun z => by simp [Function.uncurry,F,Twist.m_norm]
  have he (l : Z m) :
      (∫ θ, F θ l ∂haar m) = if l = -k then c l else 0 := by
    have e (θ : Torus m) : F θ l = c l * mFourier (-k + -l) θ := by
      rw [mFourier_add,mFourier_neg (n := l)]
      unfold F
      ring
    have ek : -k + -l = 0 ↔ l = -k := by rw [← sub_eq_add_neg,sub_eq_zero,eq_comm]
    simp only [e,integral_const_mul,torus_integral_char,ek]
    split <;> simp
  rw [coeff_integral]
  simp only [series,← integral_const_mul]
  have hR : Integrable (fun l => ∫ θ, F θ l ∂haar m) Measure.count := hI.integral_prod_right
  rw [integral_integral_swap hI,integral_countable hR]
  simp [he,Measure.real_def]

theorem series_parseval (hi : Integrable c Measure.count)
    (h2 : Integrable (fun l => ‖c l‖^2) Measure.count) :
    (∫ θ, ‖series c θ‖^2 ∂haar m) = ∫ l, ‖c l‖^2 ∂Measure.count := by
  rw [← (torus_parseval (series_memLp c)).tsum_eq,integral_countable h2]
  simp only [series_coeff hi,Measure.real_def,Measure.count_singleton,
    ENNReal.toReal_one,one_smul]
  exact (Equiv.neg (Z m)).tsum_eq (fun l => ‖c l‖^2)

#print axioms series_coeff
#print axioms series_parseval
end Cyclic.Sharp.Ext
