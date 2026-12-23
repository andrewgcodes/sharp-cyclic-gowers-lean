import OrdersTestGrowth

/-! Raise the Fourier estimate to a quantitative agreement
by Bernoulli's inequality. No logarithm estimate is needed. -/
noncomputable section
namespace Cyclic.Orders.Joint.Test
open Finset
open Sharp (Grid Z phase)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {m n M J : ℕ} {I X W : Type} [Fintype X] [Fintype W]

theorem close_power {d : ℕ} (hd : 1 ≤ d) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x^(d*(J+2)) ≤ 2^(J+1)*y^(d*(J+2))) :
    d*(x-y) ≤ x := by
  by_contra! he
  have h₁ : 0 < x := by
    by_contra! hn
    have hz := le_antisymm hn hx
    rw [hz] at he
    exact he.not_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))
  have h₂ : 0 < y := by
    by_contra! hn
    rw [le_antisymm hn hy,zero_pow (Nat.mul_pos hd (by omega)).ne',mul_zero] at h
    exact h.not_gt (by positivity)
  have hp : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have hh : (1/(d:ℝ)+1)*y ≤ x := by
    rw [add_mul,one_mul,one_div,← div_eq_inv_mul,← le_sub_iff_add_le,div_le_iff₀ hp]
    have hxy : y < x := by
      have h₀ : 0 < x-y := pos_of_mul_pos_right (h₁.trans he) hp.le
      linarith only [h₀]
    linarith only [hxy,he]
  have hu : 2*y^d ≤ x^d := by
    apply le_trans _ (pow_le_pow_left₀ (by positivity) hh d)
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hl := one_add_mul_le_pow (show (-2:ℝ) ≤ 1/d by
      exact (show (-2:ℝ) ≤ 0 by norm_num).trans (by positivity)) d
    rw [mul_one_div,div_self hp.ne'] at hl
    rw [add_comm (1/(d:ℝ))]
    linarith only [hl]
  have hh' := pow_le_pow_left₀ (by positivity) hu (J+2)
  rw [mul_pow,← pow_mul,← pow_mul] at hh'
  exact (mul_lt_mul_of_pos_right
    (pow_lt_pow_right₀ (show (1:ℝ)<2 by norm_num) (show J+1 < J+2 by omega))
    (pow_pos h₂ (d*(J+2)))).not_ge (hh'.trans h)

def loss (z : X → ℂ) := ∑ x, ∑ y, ‖z x - z y‖^2

theorem loss_eq (z : X → ℂ) (hz : ∀ x, ‖z x‖=1) :
    loss z = 2*((Fintype.card X:ℝ)^2-‖∑ x,z x‖^2) := by
  have hh (x y : X) : ‖z x - z y‖^2 = 2 - 2*(z x * conj (z y)).re := by
    have hx := Complex.mul_conj (z x)
    have hy := Complex.mul_conj (z y)
    rw [Complex.normSq_eq_norm_sq,hz] at hx hy
    have e : (z y * conj (z x)).re = (z x * conj (z y)).re := by
      simp [Complex.mul_re]
      ring
    have hr := congrArg Complex.re (Complex.mul_conj (z x-z y))
    rw [Complex.normSq_eq_norm_sq,map_sub,sub_mul,mul_sub,mul_sub,hx,hy] at hr
    simp only [Complex.sub_re,Complex.ofReal_re,e] at hr
    linarith only [hr]
  have he : ∑ x, ∑ y, (z x * conj (z y)).re = ‖∑ x,z x‖^2 := by
    simp only [← Complex.re_sum,← mul_sum,← sum_mul,← map_sum]
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_re]
  simp only [loss,hh,sum_sub_distrib,← mul_sum,he,sum_const,card_univ,nsmul_eq_mul]
  ring

#print axioms close_power
#print axioms loss_eq
end Cyclic.Orders.Joint.Test
end
