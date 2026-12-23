import SharpGowersSectionFourier

/-! Fourier coefficients and arbitrary subtorus averages of an absolutely
convergent series with nonnegative coefficients. -/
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


theorem integrate_series {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {w : Z t → ℝ} {χ : Z t → X → ℂ} {f : X → ℂ}
    (hw : ∀ k, 0 ≤ w k) (hs : Summable w) (hm : ∀ k, Measurable (χ k))
    (hu : ∀ k x, ‖χ k x‖ = 1) (he : ∀ x, HasSum (fun k => (w k:ℂ) * χ k x) (f x)) :
    HasSum (fun k => (w k:ℂ) * ∫ x, χ k x ∂μ) (∫ x, f x ∂μ) := by
  have h := hasSum_integral_of_dominated_convergence (μ := μ) (f := f)
    (F := fun k x => (w k:ℂ)*χ k x) (fun k _ => w k)
    (fun k => (measurable_const.mul (hm k)).aestronglyMeasurable)
    (fun k => Eventually.of_forall fun x => by
      rw [norm_mul,hu,Complex.norm_real,Real.norm_of_nonneg (hw _),mul_one])
    (Eventually.of_forall fun _ => hs) (integrable_const _) (Eventually.of_forall he)
  simpa only [integral_const_mul] using h

theorem series_coefficient {w : Z t → ℝ} {f : Torus t → ℂ}
    (hw : ∀ k, 0 ≤ w k) (hs : Summable w)
    (he : ∀ x, HasSum (fun k => (w k:ℂ)*mFourier k x) (f x)) (k : Z t) :
    mFourierCoeff f k = ↑(w k) := by
  let g := fun x => mFourier (-k) x * f x
  have h (x : Torus t) : HasSum (fun i => (w i:ℂ) * mFourier (i-k) x) (g x) := by
    refine ((he x).mul_left (mFourier (-k) x)).congr_fun fun i => ?_
    rw [sub_eq_add_neg,mFourier_add]
    ring
  have hh := integrate_series (haar t) (χ := fun i => mFourier (i-k)) hw hs
    (fun i => (mFourier _).continuous.measurable) (fun _ _ => Twist.m_norm _ _) h
  rw [coeff_integral]
  apply hh.tsum_eq.symm.trans
  simp only [torus_integral_char,sub_eq_zero,mul_ite,mul_one,mul_zero]
  rw [tsum_eq_single k (fun i hi => if_neg hi),if_pos rfl]

theorem subtorus_integral {r : ℕ} (τ : Torus r →+ Torus t) (k : Z t) :
    (∫ z, mFourier k (τ z) ∂haar r) =
      open scoped Classical in if (∀ z, mFourier k (τ z) = 1) then 1 else 0 := by
  classical
  by_cases he : ∀ z, mFourier k (τ z) = 1
  · simp [he]
  rw [if_neg he]
  push Not at he
  obtain ⟨x,hx⟩ := he
  apply haar_char_zero (haar r) (fun z => mFourier k (τ z)) _ hx
  intro a c
  rw [map_add,torus_char_add]

open scoped Classical
theorem average_series {r : ℕ} {w : Z t → ℝ} {f : Torus t → ℂ}
    (hw : ∀ k, 0 ≤ w k) (hs : Summable w)
    (he : ∀ x, HasSum (fun k => (w k:ℂ)*mFourier k x) (f x))
    (τ : Torus r →+ Torus t) (hτ : Measurable τ) :
    HasSum (fun k => if ∀ x, mFourier k (τ x) = 1 then w k else 0)
      (∫ x, f (τ x) ∂haar r).re := by
  have hh := integrate_series (haar r) (χ := fun k x => mFourier k (τ x))
    hw hs (fun k => (mFourier k).continuous.measurable.comp hτ)
    (fun _ _ => Twist.m_norm _ _) (fun x => he (τ x))
  refine (RCLike.hasSum_re ℂ hh).congr_fun fun k => ?_
  rw [subtorus_integral]
  split <;> simp

#print axioms series_coefficient
#print axioms average_series
end Cyclic.Sharp.Lifted
