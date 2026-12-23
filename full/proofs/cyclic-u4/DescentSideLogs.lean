import DescentSharp
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Quantitative conversion of the sum count to the logarithmic lower
bound, using real logarithms of base two throughout. -/
noncomputable section
namespace Cyclic.DescentSide
open DescentSharp Real
set_option autoImplicit false

abbrev lg := Real.logb 2

variable {n b M d C : ℕ} {T : ℝ}

lemma lg_pow_two (j : ℕ) : lg ((2:ℝ)^j) = j := by
  rw [lg,logb_pow,logb_self_eq_one (by norm_num),mul_one]

lemma lg_loss (n : ℕ) : lg (2 * (loss n : ℝ)) = (bits n : ℝ) + 1 := by
  rw [loss,Nat.cast_pow,Nat.cast_ofNat,← pow_succ',lg_pow_two,Nat.cast_add,Nat.cast_one]

lemma log_sum_count (hn : 2 ≤ n) (hb : 0 < b) (hT : 1 ≤ T)
    (h : b^((n-1)*n) ≤ (2*n*⌊T⌋₊+1)^d) :
    ((n:ℝ)-1)*n*lg b ≤ (d:ℝ)*lg (2*n*T+1) := by
  have ht : 0 ≤ T := by linarith
  have hh : (b:ℝ)^((n-1)*n) ≤ (2*(n:ℝ)*T+1)^d := by
    calc
      _ ≤ (2*(n:ℝ)*(⌊T⌋₊:ℝ)+1)^d := by exact_mod_cast h
      _ ≤ _ := by gcongr; exact Nat.floor_le ht
  have hl := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) hh
  rw [logb_pow,logb_pow,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one] at hl
  exact hl

lemma alphabet_logs (hn : 2 ≤ n) (hb : 2 ≤ b) (hm : b^n ≤ M) (hM : M ≤ b^(n+n)) :
    lg (2*(loss n:ℝ)) * lg M ≤ 100 * (((n:ℝ)-1)*n*lg b) := by
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hb' : 2 ≤ (b:ℝ) := by exact_mod_cast hb
  have hm' : 0 < (M:ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by positivity : 0 < b^n) hm
  have hl := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) hm'
    (by exact_mod_cast hM : (M:ℝ) ≤ (b:ℝ)^(n+n))
  rw [logb_pow,Nat.cast_add] at hl
  have hh : lg (2*(loss n:ℝ)) ≤ 25*n := by
    rw [lg_loss,bits]
    push_cast
    linarith
  have h₀ : 0 ≤ lg (2*(loss n:ℝ)) := by rw [lg_loss]; positivity
  have h₁ : 0 ≤ lg b := logb_nonneg (by norm_num) (by linarith)
  calc
    _ ≤ (25*(n:ℝ)) * (((n:ℝ)+n)*lg b) :=
      (mul_le_mul_of_nonneg_left hl h₀).trans (mul_le_mul_of_nonneg_right hh (by positivity))
    _ ≤ _ := by
      linarith only [mul_nonneg (sub_nonneg.mpr hn') (mul_nonneg (Nat.cast_nonneg n) h₁)]

lemma overhead (hn : 2 ≤ n) (hT : 1 ≤ T) :
    lg (2*n*T+1) ≤ 2*(n:ℝ)+lg T := by
  have ht : 0 < T := by linarith
  have hs : 2*n+1 ≤ 2^(2*n) := Nat.lt_two_pow_self
  have he : (2:ℝ)*n+1 ≤ 2^(2*n) := by exact_mod_cast hs
  have hu : (2:ℝ)*n*T+1 ≤ 2^(2*n)*T := by
    linarith only [hT,mul_le_mul_of_nonneg_right he ht.le]
  have h := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) hu
  rw [logb_mul (by positivity) ht.ne',logb_pow,logb_self_eq_one (by norm_num),
    mul_one,Nat.cast_mul,Nat.cast_ofNat] at h
  exact h

def radix (n L : ℕ) := width n (L+n+1)

lemma radix_ge (n L : ℕ) : 2 ≤ radix n L := by
  rw [radix,width]
  exact (by norm_num : 2 ≤ 2^1).trans (Nat.pow_le_pow_right (by norm_num) (by omega))

lemma log_radix (n L : ℕ) : 16*(n:ℝ)^2 ≤ lg (radix n L) := by
  rw [radix,width,Nat.cast_pow,Nat.cast_ofNat,lg_pow_two,bits]
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) n,Nat.cast_nonneg (α := ℝ) L]

lemma absorb (hn : 2 ≤ n) (hC : 625*C ≤ n)
    (hd : (d:ℝ) ≤ C*(lg (2*(loss n:ℝ)))^2) (hb : 16*(n:ℝ)^2 ≤ lg b)
    (hT : 1 ≤ T) (h : ((n:ℝ)-1)*n*lg b ≤ (d:ℝ)*lg (2*n*T+1)) :
    ((n:ℝ)-1)*n*lg b ≤ 2*d*lg T := by
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hc : 625*(C:ℝ) ≤ n := by exact_mod_cast hC
  have h₀ : 0 ≤ lg (2*(loss n:ℝ)) := by rw [lg_loss]; positivity
  have hl : lg (2*(loss n:ℝ)) ≤ 25*n := by
    rw [lg_loss,bits]
    push_cast
    linarith
  have hd' : (d:ℝ) ≤ (n:ℝ)^3 := calc
    _ ≤ C*(lg (2*(loss n:ℝ)))^2 := hd
    _ ≤ C*(25*(n:ℝ))^2 := by gcongr
    _ = (625*(C:ℝ))*(n:ℝ)^2 := by ring
    _ ≤ (n:ℝ)*(n:ℝ)^2 := by gcongr
    _ = _ := by ring
  have ha : 4*(d:ℝ)*n ≤ ((n:ℝ)-1)*n*lg b := calc
    _ ≤ 4*(n:ℝ)^3*n := by gcongr
    _ ≤ ((n:ℝ)-1)*n*(16*(n:ℝ)^2) := by
      linarith only [mul_nonneg (sub_nonneg.mpr hn') (pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 3),
        pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 4]
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (mul_nonneg (by linarith) (by positivity))
  linarith only [ha,h,mul_le_mul_of_nonneg_left (overhead hn hT) (Nat.cast_nonneg d)]

#print axioms log_sum_count
#print axioms alphabet_logs
#print axioms absorb

end Cyclic.DescentSide
