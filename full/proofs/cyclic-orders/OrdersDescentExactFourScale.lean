import OrdersDescentExactFourStates

/-! A common dyadic budget for all chart bounds and the smaller
radius used in the packet increment identity. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.Fast
open Sharp (eps)
set_option autoImplicit false
variable {m u q n p r M : ℕ} {γ : Fin m → ZMod p} {χ : Fin r → ZMod p} {W : ℝ}

def budget (n : ℕ) := (2:ℝ)^(30*n)

lemma budget_four (hn : 2 ≤ n) : 4 ≤ budget n := by
  exact (by norm_num : (4:ℝ) ≤ 2^2).trans (pow_le_pow_right₀ (by norm_num) (by omega))

structure Cost (m u q n : ℕ) : Prop where
  coarse : scale (m+u) q * (5*(2:ℝ)^n) ≤ budget n / 2
  inverse : scale (m+u) q ^ 2 * (10 * (budget n)⁻¹) ≤ eps n
  fine : scale (m+u) q * ((2:ℝ)^n * eps (100*n)) ≤ (budget n)⁻¹

theorem cost (hn : 2 ≤ n) (hm : m ≤ n) (hu : u ≤ n) (hq : q ≤ n) : Cost m u q n := by
  have hscale : scale (m+u) q ≤ (2:ℝ)^(2*n) := by
    have hz : 1 + (m+u) + q ≤ 4 * n := by omega
    have hl : 4*n ≤ 2^(2*n) := by
      have hp : 4 ≤ 2^n := (by decide : 4 ≤ 2^2).trans (Nat.pow_le_pow_right (by decide) hn)
      rw [two_mul,pow_add]
      exact Nat.mul_le_mul hp Nat.lt_two_pow_self.le
    unfold scale
    exact_mod_cast hz.trans hl
  have h₁ := scale_one (m+u) q
  constructor
  · unfold budget
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
    calc
      _ ≤ (2:ℝ)^(2*n) * (2^3*2^n) * 2 := by gcongr; norm_num
      _ = (2:ℝ)^(2*n+(3+n)+1) := by simp only [pow_add,pow_one]
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  · rw [budget,eps,← mul_assoc,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    calc
      _ ≤ ((2:ℝ)^(2*n))^2 * 2^4 * 2^n := by gcongr; norm_num
      _ = (2:ℝ)^(2*n*2+4+n) := by rw [← pow_mul,← pow_add,← pow_add]
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  rw [budget,eps,one_div,← mul_assoc,← div_eq_mul_inv,← one_div,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  calc
    _ ≤ (2:ℝ)^(2*n) * 2^n * 2^(30*n) := by gcongr
    _ = (2:ℝ)^(2*n+n+30*n) := by rw [← pow_add,← pow_add]
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)

lemma Cost.small {P : Projection γ χ u q ((2:ℝ)^n) W M} (h : Cost m u q n)
    {y : ZMod p} (ha : Bohr γ (eps (100*n)) y) (hb : Bohr χ (eps (100*n)) y) :
    Fits P y (step P y) ∧ read P (step P y) = (chars γ y,chars γ y) ∧
    ‖encode P.R P.dual (step P y)‖ ≤ (budget n)⁻¹ := by
  have hx : ‖full γ χ y‖ ≤ eps (100*n) := by
    rw [Prod.norm_def]
    exact max_le (chars_bound _ (eps_pos _).le ha) (chars_bound _ (eps_pos _).le hb)
  have hl : eps (100*n) ≤ ((2:ℝ)^n)⁻¹ := by
    simpa only [eps,one_div] using eps_le (show n ≤ 100*n by omega)
  obtain ⟨h₁,h₂⟩ := step_fit P _ (hx.trans hl)
  refine ⟨h₁,h₂,(encode_bound _ _ _).trans (le_trans ?_ h.fine)⟩
  exact mul_le_mul_of_nonneg_left ((step_norm P (one_le_pow₀ (by norm_num)) _).trans
    (mul_le_mul_of_nonneg_left hx (by positivity))) (zero_le_one.trans (scale_one _ _))

#print axioms cost
#print axioms Cost.small
end Cyclic.Orders.NearFour.Exact.Fast
end
