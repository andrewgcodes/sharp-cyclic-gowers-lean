import OrdersNearDefs

/-!
# Linear entropy budget and the final power

All constants are fixed before the cube density is specified. Squaring
the scalar threshold doubles its real exponent exactly, without rounding.
-/
noncomputable section
namespace Cyclic.Orders.Near
set_option autoImplicit false
variable {K A e : ℝ} {n C₀ m R : ℕ}

def budget (K : ℝ) (C₀ m : ℕ) : ℝ := 4*K*(m+1)*(C₀+1)

lemma budget_pos (hK : 0 < K) (C₀ m : ℕ) : 0 < budget K C₀ m := by
  unfold budget
  positivity

lemma budget_spare (hK : 0 < K) (hn : 2 ≤ n) (C₀ m : ℕ) :
    (m:ℝ)*((C₀:ℝ)*n+1) < budget K C₀ m * n * (1/(4*K)) := by
  have he : budget K C₀ m * n * (1/(4*K)) = ((m:ℝ)+1)*(C₀+1)*n := by
    unfold budget
    field_simp
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  rw [he,mul_assoc]
  exact (mul_le_mul_of_nonneg_left (show (C₀:ℝ)*n + 1 ≤ (C₀+1)*n by linarith)
    (Nat.cast_nonneg m)).trans_lt
    (mul_lt_mul_of_pos_right (lt_add_one _) (by positivity))

theorem threshold_exponent (K : ℝ) (hA : 0 < A) (he : 0 ≤ e) (m : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {n R : ℕ}, 2 ≤ n →
      (R:ℝ)/2 ≤ (m * (K * (1+A*n)^(e/2)))^2 →
      ((R+1:ℕ):ℝ) ≤ C*(n:ℝ)^e := by
  let b : ℝ := 2*((m:ℝ)*K)^2*(1+A)^e
  obtain ⟨C,hC⟩ := exists_nat_gt (b+1)
  refine ⟨C,?_,?_⟩
  · have hb : 0 ≤ b := by unfold b;positivity
    exact_mod_cast (show (1:ℝ) ≤ C by linarith)
  intro n R hn h
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hpow : ((1+A*n)^(e/2))^2 = (1+A*n)^e := by
    rw [← Real.rpow_mul_natCast (by positivity)]
    push_cast
    rw [div_mul_cancel₀ _ (by norm_num)]
  have hle : (1+A*n)^e ≤ (1+A)^e*(n:ℝ)^e := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) (by linarith) he
  rw [← mul_assoc,mul_pow,hpow] at h
  have hr : (R:ℝ) ≤ b*(n:ℝ)^e := by
    unfold b
    rw [mul_assoc,mul_assoc]
    linarith only [h,mul_le_mul_of_nonneg_left hle (sq_nonneg ((m:ℝ)*K))]
  rw [Nat.cast_add,Nat.cast_one]
  refine (add_le_add hr (Real.one_le_rpow hn' he)).trans ?_
  rw [← add_one_mul]
  exact mul_le_mul_of_nonneg_right hC.le (by positivity)

#print axioms budget_spare
#print axioms threshold_exponent
end Cyclic.Orders.Near
