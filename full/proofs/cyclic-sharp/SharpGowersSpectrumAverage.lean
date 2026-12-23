import SharpGowersSeries

/-! Positive spectrum of an integrable family of torus autocorrelations. -/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal ComplexConjugate Matrix
namespace Cyclic.Sharp.Lifted
set_option autoImplicit false

variable {d m : ℕ}
variable {t : ℕ} {M : Mat d m} {P : Z d → Cover d m → ℝ} {Q : Cover d m → ℂ}
variable {v : Torus t → Cover d m} {b : Torus t → Cover d m → ℝ}
open Gowers (delta)
open UnitAddTorus


variable {X : Type} [MeasurableSpace X] {μ : Measure X} {f : X → Torus t → ℂ}

theorem measurable_coeff (hm : Measurable (Function.uncurry f)) (k : Z t) :
    Measurable (fun x => mFourierCoeff (f x) k) := by
  simp only [coeff_integral]
  have hu : Measurable (fun p : X × Torus t => mFourier (-k) p.2 * f p.1 p.2) :=
    ((mFourier _).continuous.measurable.comp measurable_snd).mul hm
  exact hu.stronglyMeasurable.integral_prod_right'.measurable

def weight (f : X → Torus t → ℂ) (k : Z t) (x : X) := ‖mFourierCoeff (f x) k‖^2
def meanWeight (μ : Measure X) (f : X → Torus t → ℂ) (k : Z t) := ∫ x, weight f k x ∂μ

omit [MeasurableSpace X] in
theorem weight_nonneg (f : X → Torus t → ℂ) (k : Z t) (x : X) : 0 ≤ weight f k x :=
  sq_nonneg _

theorem meanWeight_nonneg (μ : Measure X) (f : X → Torus t → ℂ) (k : Z t) :
    0 ≤ meanWeight μ f k := integral_nonneg (weight_nonneg f k)

variable (hm : Measurable (Function.uncurry f)) (hu : ∀ x z, ‖f x z‖ ≤ 1)
  (hi : Integrable (fun x => ∫ y, ‖f x y‖^2 ∂haar t) μ)

include hm hu
theorem weight_sum (x : X) :
    HasSum (fun k => weight f k x) (∫ y, ‖f x y‖^2 ∂haar t) :=
  torus_parseval (MemLp.of_bound hm.of_uncurry_left.aestronglyMeasurable 1
    (Eventually.of_forall (hu x)))

include hi
theorem weight_integrable : Integrable (fun x => ∑' k, weight f k x) μ := by
  simp only [fun x => (weight_sum hm hu x).tsum_eq]
  exact hi

theorem meanWeight_sum : HasSum (meanWeight μ f) (∫ x, ∫ y, ‖f x y‖^2 ∂haar t ∂μ) := by
  exact hasSum_integral_of_dominated_convergence (μ := μ)
    (f := fun x => ∫ y, ‖f x y‖^2 ∂haar t) (F := weight f) (weight f)
    (fun k => ((measurable_coeff hm k).norm.pow_const (2:ℕ)).aestronglyMeasurable)
    (fun k => Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (weight_nonneg _ _ _)])
    (Eventually.of_forall fun x => (weight_sum hm hu x).summable)
    (weight_integrable hm hu hi) (Eventually.of_forall (weight_sum hm hu))

theorem meanWeight_series (z : Torus t) :
    HasSum (fun k => (meanWeight μ f k : ℂ) * mFourier k z)
      (∫ x, Twist.ac (f x) z ∂μ) := by
  have he := hasSum_integral_of_dominated_convergence (μ := μ)
    (f := fun x => Twist.ac (f x) z)
    (F := fun k x => (weight f k x : ℂ) * mFourier k z) (weight f)
    (fun k => (((measurable_coeff hm k).norm.pow_const (2:ℕ)).complex_ofReal.mul
      measurable_const).aestronglyMeasurable)
    (fun k => Eventually.of_forall fun x => by
      rw [norm_mul,Twist.m_norm,Complex.norm_real,Real.norm_of_nonneg (weight_nonneg _ _ _),mul_one])
    (Eventually.of_forall fun x => (weight_sum hm hu x).summable)
    (weight_integrable hm hu hi) (Eventually.of_forall fun x =>
      torus_ac_series hm.of_uncurry_left (hu x) z)
  simpa only [integral_mul_const,integral_complex_ofReal,meanWeight] using he

#print axioms meanWeight_sum
#print axioms meanWeight_series
end Cyclic.Sharp.Lifted
