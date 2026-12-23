import SharpGowersRadicalDefs
import SharpGowersTwistFourier

/-! The pointwise Fourier series of an autocorrelation on a torus.
We use Parseval on two translated L² functions. -/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal ComplexConjugate Matrix
namespace Cyclic.Sharp.Lifted
set_option autoImplicit false

variable {d m : ℕ}

open UnitAddTorus

theorem torus_pair {f g : Torus d → ℂ} (hf : MemLp f 2 (haar d)) (hg : MemLp g 2 (haar d)) :
    HasSum (fun k => conj (mFourierCoeff f k) * mFourierCoeff g k)
      (∫ x, conj (f x)*g x ∂haar d) := by
  let F := hf.toLp f
  let G := hg.toLp g
  have he : (fun x => F x) =ᵐ[haar d] f := hf.coeFn_toLp
  have hj : (fun x => G x) =ᵐ[haar d] g := hg.coeFn_toLp
  have hp : (∫ x, conj (f x)*g x ∂haar d) = ∫ x, conj (F x)*G x ∂haar d := by
    apply integral_congr_ae
    filter_upwards [he,hj] with x hx hy
    rw [hx,hy]
  rw [hp]
  refine (hasSum_prod_mFourierCoeff F G).congr_fun fun k => ?_
  have h1 : mFourierCoeff f k = mFourierCoeff F k := by
    rw [coeff_integral,coeff_integral]
    exact integral_congr_ae (EventuallyEq.mul EventuallyEq.rfl he.symm)
  have h2 : mFourierCoeff g k = mFourierCoeff G k := by
    rw [coeff_integral,coeff_integral]
    exact integral_congr_ae (EventuallyEq.mul EventuallyEq.rfl hj.symm)
  rw [h1,h2]

theorem torus_shift_coeff (f : Torus d → ℂ) (k : Z d) (a : Torus d) :
    mFourierCoeff (fun x => f (x+a)) k = mFourierCoeff f k * mFourier k a := by
  rw [coeff_integral,coeff_integral, ← integral_add_right_eq_self (μ := haar d)
    (fun x => mFourier (-k) x * f x) a, ← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [Twist.m_shift k a x,add_comm a x]
  ring

theorem torus_ac_series {f : Torus d → ℂ} (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1)
    (a : Torus d) :
    HasSum (fun k : Z d => (↑(‖mFourierCoeff f k‖^2) : ℂ) * mFourier k a)
      (∫ x, conj (f x) * f (x+a) ∂haar d) := by
  have h1 : MemLp f 2 (haar d) := MemLp.of_bound hf.aestronglyMeasurable 1
    (Eventually.of_forall hb)
  have h2 : MemLp (fun x => f (x+a)) 2 (haar d) :=
    MemLp.of_bound (show Measurable _ by fun_prop).aestronglyMeasurable 1
      (Eventually.of_forall fun _ => hb _)
  refine (torus_pair h1 h2).congr_fun fun k => ?_
  rw [torus_shift_coeff,← mul_assoc,Complex.conj_mul',Complex.ofReal_pow]

#print axioms torus_ac_series
end Cyclic.Sharp.Lifted
