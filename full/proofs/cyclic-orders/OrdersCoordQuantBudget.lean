import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A single linear number of dyadic scales suffices for normalization.
The product dimension and the final Lipschitz loss are polynomial in B. -/
namespace Cyclic.Orders.Nil
set_option autoImplicit false

theorem normalization_cost (k a c : ℕ) : ∃ C : ℕ, 1 ≤ C ∧ ∀ {d B : ℕ}, 2 ≤ B → d ≤ B →
    ∃ n : ℕ, let K := ((2*((d:ℝ)+1))^a)^(k+2)
             let L := (2*((d:ℝ)+1)*(2:ℝ)^B)^c
             (n+1)*((d+1)^k)^2 ≤ B^C ∧ Real.sqrt 2 * (8*K*K*(2:ℝ)^k) ≤ (B:ℝ)^C ∧
             (2:ℝ)^B * L * K ≤ 2^n := by
  let e := 3*a*(k+2)
  let q := 1 + 4*c + e
  refine ⟨max (q+1 + 2*k*2) (1+(3+e+e+k)), by omega, ?_⟩
  intro d B hB hd
  refine ⟨B*q, ?_⟩
  have hd₂ : d+1 ≤ B^2 := by nlinarith
  have hb : (2:ℝ) ≤ B := by exact_mod_cast hB
  have hb₁ : (1:ℝ) ≤ B := by linarith
  have hd₃ : 2*((d:ℝ)+1) ≤ (B:ℝ)^3 := by
    have hd' : (d:ℝ)+1 ≤ (B:ℝ)^2 := by exact_mod_cast hd₂
    rw [show 3 = 2 + 1 from rfl,pow_succ,mul_comm]
    exact mul_le_mul hd' hb (by norm_num) (by positivity)
  have hK : ((2*((d:ℝ)+1))^a)^(k+2) ≤ (B:ℝ)^e := by
    unfold e
    rw [pow_mul,pow_mul]
    gcongr
  refine ⟨?_,?_,?_⟩
  · have hq : q+1 ≤ B^q := Nat.le_trans Nat.lt_two_pow_self (Nat.pow_le_pow_left hB q)
    have hn : B*q + 1 ≤ B^(q+1) := by
      rw [pow_succ,mul_comm (B^q)]
      exact le_trans (by nlinarith) (Nat.mul_le_mul_left B hq)
    apply le_trans _ (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
    rw [pow_add,pow_mul B (2*k),pow_mul B 2 k]
    exact Nat.mul_le_mul hn (Nat.pow_le_pow_left (Nat.pow_le_pow_left hd₂ k) 2)
  · have hs : Real.sqrt 2 ≤ (B:ℝ) :=
      le_trans (by rw [Real.sqrt_le_iff]; norm_num) hb
    have h8 : (8:ℝ) ≤ (B:ℝ)^3 := by
      exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hb 3)
    apply le_trans _ (pow_le_pow_right₀ hb₁ (le_max_right _ _))
    conv_rhs => rw [pow_add,pow_one,pow_add,pow_add,pow_add]
    gcongr
  · have hpow : (B:ℝ) ≤ (2:ℝ)^B := by exact_mod_cast (Nat.lt_two_pow_self (n := B)).le
    have hL : 2*((d:ℝ)+1)*(2:ℝ)^B ≤ ((2:ℝ)^B)^4 := by
      rw [show 4 = 3+1 from rfl,pow_succ]
      exact mul_le_mul_of_nonneg_right
        (hd₃.trans (pow_le_pow_left₀ (by positivity) hpow 3)) (by positivity)
    have hK' := hK.trans (pow_le_pow_left₀ (by positivity) hpow e)
    unfold q
    conv_rhs => rw [pow_mul,pow_add,pow_add,pow_one,pow_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hL c)
      (by positivity)) hK' (by positivity) (by positivity)

#print axioms normalization_cost
end Cyclic.Orders.Nil
