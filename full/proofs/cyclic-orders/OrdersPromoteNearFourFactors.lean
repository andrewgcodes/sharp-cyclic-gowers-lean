import OrdersPromoteNearFourDefs
import OrdersPromoteNearFourLoss
import OrdersMomentsNearFourBasic

/-! The exponentially small tail has total mass at most one.
The same relative loss controls all three factors. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Selector.Stability
open Finset
open scoped Classical
set_option autoImplicit false
variable {m : ℕ} {η R r x y δ ε : ℝ}

lemma tail_card {n m : ℕ} (h : n ≤ 2^m) : (n:ℝ) * τ m ≤ 1 := by
  have hn : (n:ℝ) ≤ (2:ℝ)^m := by exact_mod_cast h
  have h₂ : (2:ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
  have ht : (n:ℝ) ≤ Real.exp m := by
    simpa only [← Real.exp_nat_mul, mul_one] using hn.trans (pow_le_pow_left₀ (by norm_num) h₂ m)
  refine (mul_le_mul_of_nonneg_right ht (τ_pos m).le).trans ?_
  rw [τ,← Real.exp_add,Real.exp_le_one_iff]
  linarith [Nat.cast_nonneg (α := ℝ) m]

lemma loss_taper (hR : 1 ≤ R) (hr : 0 ≤ r) (ha : 20*((m:ℝ)+1)*|x-y| ≤ r) :
    Loss r (τ m) (taper m R x) (taper m R y) := by
  apply Loss.taper hr (τ_pos _).le
  have he : |max (x-R) 0 / R - max (y-R) 0 / R| ≤ |x-y| := by
    rw [← sub_div,abs_div,abs_of_pos (by linarith : 0 < R)]
    refine (div_le_self (abs_nonneg _) hR).trans ?_
    simpa only [sub_sub_sub_cancel_right] using abs_max_sub_max_le_abs (x-R) (y-R) 0
  rw [← mul_sub]
  apply (le_abs_self _).trans
  rw [abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 20),
    abs_of_pos (by positivity : 0 < (m:ℝ)+1)]
  exact (mul_le_mul_of_nonneg_left he (by positivity)).trans ha

lemma loss_gate (hη : 0 < η) (ha : A m η*|x-y| ≤ r) :
    Loss r 0 (gate m η x) (gate m η y) := by
  apply Loss.exp
  rw [← mul_sub]
  apply (le_abs_self _).trans
  rw [abs_mul,abs_neg,abs_of_pos (A_pos m hη)]
  have he : |max (η/3-x) 0 - max (η/3-y) 0| ≤ |x-y| := by
    simpa only [sub_sub_sub_cancel_left,abs_sub_comm y x] using
      abs_max_sub_max_le_abs (η/3-x) (η/3-y) 0
  exact (mul_le_mul_of_nonneg_left he (A_pos _ hη).le).trans ha

lemma loss_kernel (hη : 0 < η) (ha : B m η*|x-y| ≤ r) :
    Loss r 0 (kernel m η x) (kernel m η y) := by
  apply Loss.exp
  rw [← mul_sub]
  apply (le_abs_self _).trans
  rwa [abs_mul,abs_neg,abs_of_pos (B_pos _ hη)]

lemma lipschitz_taper (m : ℕ) (hη : 0 < η) (hu : η ≤ 1) :
    20*((m:ℝ)+1) ≤ B m η := by
  rw [B,le_div_iff₀ hη]
  apply (mul_le_of_le_one_right (by positivity) hu).trans
  nlinarith [Nat.cast_nonneg (α := ℝ) m]

lemma lipschitz_gate (m : ℕ) (hη : 0 < η) : A m η ≤ B m η := by
  rw [A,B]
  apply div_le_div_of_nonneg_right _ hη.le
  nlinarith [Nat.cast_nonneg (α := ℝ) m]

lemma rate (m : ℕ) (hη : 0 < η) (hu : η ≤ 1) (hd : 0 ≤ δ) (he : 0 ≤ ε)
    (hr : r = B m η * (2*(δ+ε))) :
    4*(r+r+(r+r)) + 2*δ ≤ sensitivity m η*(δ+ε) := by
  have hh : 32*B m η + 2 ≤ sensitivity m η := by
    rw [B,sensitivity]
    field_simp
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  rw [hr]
  linarith only [mul_le_mul_of_nonneg_right hh (add_nonneg hd he),he]

#print axioms tail_card
#print axioms loss_taper
#print axioms rate
end Cyclic.Orders.NearFour.Selector.Stability
end
