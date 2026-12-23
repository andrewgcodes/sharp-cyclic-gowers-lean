import OrdersRank

/-! Converting an estimate for a dyadic cube integral into a norm
estimate, with one power for both the mass and the dimension. -/
noncomputable section
namespace Cyclic.Orders
open Sharp
set_option autoImplicit false

theorem scale (C q : ℕ) (hC : 1 ≤ C) (hq : 1 ≤ q) :
    ∃ b : ℕ, 1 ≤ b ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∃ n : ℕ, 2 ≤ n ∧ eps n ≤ δ^q ∧
        ((C*n^C:ℕ):ℝ) ≤ b * Real.logb 2 (2/δ)^b ∧ (δ/2)^b ≤ eps (C*n) := by
  let b := C*(12*q)^C + 12*q*C
  have hh : C ≤ b := (Nat.le_mul_of_pos_right _ (by positivity : 0 < (12*q)^C)).trans
    (Nat.le_add_right _ _)
  refine ⟨b,hC.trans hh,?_⟩
  intro δ hδ hu
  obtain ⟨ht,m,hm,hle,hd,hs⟩ := Control.Period.choose_scale hδ hu
  refine ⟨m*q,hm.trans (Nat.le_mul_of_pos_right m hq),?_,?_,?_⟩
  · rw [eps_pow]
    exact pow_le_pow_left₀ (eps_pos m).le (hd.trans (div_le_self hδ.le (by norm_num))) _
  · have hn : ((m*q:ℕ):ℝ) ≤ (12*q) * Real.logb 2 (2/δ) := by
      rw [Nat.cast_mul]
      nlinarith only [mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg (α := ℝ) q)]
    rw [Nat.cast_mul,Nat.cast_pow]
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hn C) (Nat.cast_nonneg _)).trans
    rw [mul_pow,← mul_assoc]
    have hb : (C:ℝ)*(12*q)^C ≤ b := by exact_mod_cast (Nat.le_add_right (C*(12*q)^C) (12*q*C))
    exact mul_le_mul hb (pow_le_pow_right₀ ht hh) (pow_nonneg (by linarith) _) (Nat.cast_nonneg _)
  · refine (pow_le_pow_of_le_one (by positivity : 0 ≤ δ/2) (by linarith)
      (show 12*q*C ≤ b from Nat.le_add_left _ _)).trans ?_
    rw [pow_mul,pow_mul,mul_comm C,eps_pow,eps_pow]
    exact pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) hs q) C

#print axioms scale
end Cyclic.Orders
end
