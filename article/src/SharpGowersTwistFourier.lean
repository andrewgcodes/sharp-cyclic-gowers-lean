import SharpGowersTwistDefs
import SharpShortBessel
import SharpShortCharacters

/-! The normalized Fourier fourth moment on a finite-dimensional torus.
The autocorrelation places the conjugate on the unshifted argument. -/
noncomputable section
open MeasureTheory Filter UnitAddTorus Finset
open scoped BigOperators ENNReal ComplexConjugate InnerProductSpace Matrix
namespace Cyclic.Sharp.Twist
set_option autoImplicit false

variable {d : ℕ} {g : Torus d → ℂ} {C : ℝ}

def ac (g : Torus d → ℂ) (a : Torus d) :=
  ∫ x, conj (g x) * g (x+a) ∂haar d

theorem m_norm (k : Z d) (x : Torus d) : ‖mFourier k x‖ = 1 := by
  simp only [mFourier,ContinuousMap.coe_mk,fourier_apply,norm_prod,Circle.norm_coe,prod_const_one]

theorem m_shift (k : Z d) (x t : Torus d) :
    mFourier (-k) t = mFourier k x * mFourier (-k) (x+t) := by
  rw [torus_char_add,← mul_assoc]
  have he : mFourier k x * mFourier (-k) x = 1 := by
    rw [← mFourier_add,add_neg_cancel,mFourier_zero]
    rfl
  rw [he,one_mul]

theorem ac_measurable (hg : Measurable g) : Measurable (ac g) := by
  have h : Measurable (fun p : Torus d × Torus d => conj (g p.2) * g (p.2+p.1)) := by fun_prop
  exact h.stronglyMeasurable.integral_prod_right.measurable

theorem ac_bound (h : ∀ x, ‖g x‖ ≤ C) (a : Torus d) : ‖ac g a‖ ≤ C*C := by
  have hc := (norm_nonneg _).trans (h 0)
  apply le_trans (norm_integral_le_of_norm_le_const (C := C*C) ?_)
  · simp
  · refine Eventually.of_forall fun x => ?_
    rw [norm_mul,Complex.norm_conj]
    exact mul_le_mul (h _) (h _) (norm_nonneg _) hc

theorem ac_shift_fourier (g : Torus d → ℂ) (k : Z d) (x : Torus d) :
    (∫ t, mFourier (-k) t * (conj (g x)*g (x+t)) ∂haar d) =
      conj (mFourier (-k) x * g x) * mFourierCoeff g k := by
  rw [coeff_integral,← integral_add_left_eq_self (μ := haar d)
    (fun t => mFourier (-k) t * g t) x,← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun t => ?_
  dsimp only
  rw [m_shift k x t,map_mul,mFourier_neg (n := k) (x := x),Complex.conj_conj]
  ring

theorem ac_coeff (hg : Measurable g) (h : ∀ x, ‖g x‖ ≤ C) (k : Z d) :
    mFourierCoeff (ac g) k = ↑(‖mFourierCoeff g k‖^2) := by
  have hc := (norm_nonneg _).trans (h 0)
  have hi : Integrable (Function.uncurry (fun t x =>
      mFourier (-k) t * (conj (g x)*g (x+t)))) ((haar d).prod (haar d)) := by
    refine Integrable.of_bound (show Measurable _ by unfold Function.uncurry; fun_prop).aestronglyMeasurable
      (C*C) (Eventually.of_forall fun p => ?_)
    simp only [Function.uncurry,norm_mul,m_norm,one_mul,Complex.norm_conj]
    exact mul_le_mul (h _) (h _) (norm_nonneg _) hc
  rw [coeff_integral]
  simp only [ac, ← integral_const_mul]
  rw [integral_integral_swap hi]
  simp only [ac_shift_fourier, integral_mul_const, integral_conj,← coeff_integral]
  rw [Complex.conj_mul',Complex.ofReal_pow]

theorem fourth_moment (hg : Measurable g) (h : ∀ x, ‖g x‖ ≤ C) :
    HasSum (fun k : Z d => ‖mFourierCoeff g k‖^4)
      (∫ a, ‖ac g a‖^2 ∂haar d) := by
  have h2 : MemLp (ac g) 2 (haar d) :=
    MemLp.of_bound (ac_measurable hg).aestronglyMeasurable _ (Eventually.of_forall (ac_bound h))
  have hp := torus_parseval h2
  simp only [ac_coeff hg h,Complex.norm_real,Real.norm_eq_abs,sq_abs,← pow_mul] at hp
  exact hp

theorem row_square (hg : Measurable g) (h : ∀ x, ‖g x‖ ≤ C) :
    (∫ b, ∫ x, conj (g x) * g (x+b) ∂haar d ∂haar d) =
      (↑(‖∫ x, g x ∂haar d‖^2) : ℂ) := by
  have hc := (norm_nonneg _).trans (h 0)
  have hi : Integrable (Function.uncurry (fun b x => conj (g x)*g (x+b)))
      ((haar d).prod (haar d)) := by
    refine Integrable.of_bound (show Measurable _ by unfold Function.uncurry; fun_prop).aestronglyMeasurable
      (C*C) (Eventually.of_forall fun p => ?_)
    simp only [Function.uncurry,norm_mul,Complex.norm_conj]
    exact mul_le_mul (h _) (h _) (norm_nonneg _) hc
  rw [integral_integral_swap hi]
  simp only [integral_const_mul,integral_add_left_eq_self,integral_mul_const,integral_conj,
    Complex.conj_mul',Complex.ofReal_pow]

theorem ac_square (hg : Measurable g) (h : ∀ x, ‖g x‖ ≤ C) (a : Torus d) :
    (∫ b, ∫ x, conj (conj (g x)*g (x+a)) * (conj (g (x+b))*g (x+b+a))
      ∂haar d ∂haar d) = (↑(‖ac g a‖^2) : ℂ) := by
  have hc := (norm_nonneg _).trans (h 0)
  apply row_square (C := C*C) (g := fun x => conj (g x)*g (x+a)) (by fun_prop)
  intro x
  rw [norm_mul, Complex.norm_conj]
  exact mul_le_mul (h _) (h _) (norm_nonneg _) hc

#print axioms ac_coeff
#print axioms fourth_moment
#print axioms ac_square
end Cyclic.Sharp.Twist
