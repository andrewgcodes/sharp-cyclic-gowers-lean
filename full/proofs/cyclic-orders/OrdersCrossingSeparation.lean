import OrdersCrossingMove
import OrdersPeel

/-! Bernoulli's inequality gives a power proportional
to the bit length of the list and the reciprocal cutoff. -/
noncomputable section
namespace Cyclic.Orders.Joint.Crossing
open Finset Gowers
open Arity (clockDiff)
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
open Sharp (eps)
variable {p M J : ℕ}


def powerSize (l J : ℕ) := 2^(l+1)*(J+1)

lemma double_weight (l : ℕ) :
    2*(1+eps l)^(2^(l+1):ℕ) ≤ (1+2*eps l)^(2^(l+1):ℕ) := by
  have hx := eps_pos l
  have hy : eps l ≤ 1 := (eps_le (Nat.zero_le l)).trans_eq (by norm_num [eps])
  have hu : (1+eps l/2)*(1+eps l) ≤ 1+2*eps l := by
    nlinarith only [mul_le_mul_of_nonneg_left hy hx.le]
  have h := one_add_mul_le_pow (show (-2:ℝ) ≤ eps l/2 by linarith) (2^(l+1):ℕ)
  have he : ((2^(l+1):ℕ):ℝ)*(eps l/2) = 1 := by
    rw [Nat.cast_pow,Nat.cast_ofNat,pow_succ,eps]
    field_simp
  rw [he] at h
  have hm : (2:ℝ) ≤ (1+eps l/2)^(2^(l+1):ℕ) := by linarith only [h]
  refine (mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ (1+eps l)^(2^(l+1):ℕ))).trans ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) hu _

theorem power_separates (l : ℕ) (hm : M ≤ 2^J) :
    separates M (powerSize l J) (eps l) := by
  have h := pow_le_pow_left₀ (by have := eps_pos l; positivity) (double_weight l) (J+1)
  rw [mul_pow,← pow_mul,← pow_mul] at h
  refine le_trans ?_ h
  apply mul_le_mul_of_nonneg_right _ (by have := eps_pos l; positivity)
  rw [pow_succ,mul_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (by norm_num)

#print axioms double_weight
#print axioms power_separates

end Cyclic.Orders.Joint.Crossing
end
