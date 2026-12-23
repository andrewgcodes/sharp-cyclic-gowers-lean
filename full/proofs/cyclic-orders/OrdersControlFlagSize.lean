import OrdersControlFlagFamily

/-! The analytically bounded part of the decoder costs a fixed
power. The number of coefficient blocks grows as n to the r. -/
noncomputable section
namespace Cyclic.Orders.Flag
open Finset Nil Nil.Bin
open Sharp (eps)
open NearFour.Exact
open scoped Classical BigOperators
set_option autoImplicit false

namespace Mask
open Agreement.Multi (flat)
variable {m r d : ℕ}

variable {k n : ℕ} {R K L : ℝ}

lemma count_bound (hr : 1 ≤ r) (hn : 2 ≤ n) (hm : m ≤ n) (hk : k ≤ n) :
    Fintype.card (Family r m k) ≤ (2+2^r)*n^r := by
  have h : n ≤ n^r := Nat.le_self_pow (by omega) _
  have ht : (m+1)^r ≤ (2*n)^r := Nat.pow_le_pow_left (by omega) _
  rw [mul_pow] at ht
  have hh := (count r m).trans ht
  unfold Family
  rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Nat.add_mul]
  omega

def exponent (r : ℕ) := r+3*(r+1)

lemma size_bound (hR : 20 ≤ R) : size r R ≤ R^(3*(r+1)) := by
  unfold size
  have hh : 4*R ≤ R^2 := by nlinarith
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh (r+1))
    (by positivity : 0 ≤ R^(r+1))).trans_eq ?_
  rw [← pow_mul,← pow_add,show r+1+2*(r+1) = 3*(r+1) by omega]

lemma cost_bound (hr : 1 ≤ r) (hR : 20 ≤ R) : cost r R ≤ R^(exponent r+1) := by
  have hp : 1 ≤ R := by linarith
  have h₀ : R ≤ R^r := le_self_pow₀ hp (by omega)
  have h₁ : R ≤ R^exponent r := h₀.trans (pow_le_pow_right₀ hp (Nat.le_add_right _ _))
  have h₂ : 8*((R^r+R)*size r R) ≤ 16*R^exponent r := by
    have he := mul_le_mul (add_le_add (le_refl (R^r)) h₀) (size_bound (r := r) hR)
      (by unfold size;positivity) (by positivity)
    refine (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 8)).trans_eq ?_
    rw [exponent,pow_add]; ring
  unfold cost
  rw [pow_succ']
  have ht := mul_le_mul_of_nonneg_right hR (by positivity : 0 ≤ R^exponent r)
  linarith

lemma cost_product (hr : 1 ≤ r) (hR : 20 ≤ R) (hk : 1 ≤ K) (hl : 0 ≤ L)
    (hk' : K ≤ R) (hl' : L ≤ R) :
    cost r R * (K*L) ≤ R^(exponent r+3) := by
  rw [show exponent r + 3 = exponent r + 1 + 2 by omega,pow_add R (exponent r + 1),sq]
  exact mul_le_mul (cost_bound hr hR) (mul_le_mul hk' hl' hl (by linarith))
    (by positivity) (by positivity)

lemma scale (r d : ℕ) (hr : 1 ≤ r) (hk : 1 ≤ K) (hl : 0 ≤ L) :
    ∃ C : ℕ, 1 ≤ C ∧ d ≤ C ∧ 2+2^r ≤ C ∧ ∀ n : ℕ, 2 ≤ n → ∃ R : ℝ, 20 ≤ R ∧
      2^n ≤ R ∧ (r:ℝ)+1 ≤ R ∧ (n:ℝ)+1 ≤ R ∧
      cost r R * (K*L) ≤ 2^(C*n) := by
  obtain ⟨i,hi⟩ := pow_unbounded_of_one_lt (20+K+L+r) (by norm_num : (1:ℝ) < 2)
  let C := d+(2+2^r)+(i+1)*(exponent r+3)
  have hc : d+(2+2^r) ≤ C := Nat.le_add_right _ _
  have hc₁ := (Nat.le_add_left (2+2^r) d).trans hc
  refine ⟨C,le_trans ((by decide : 1 ≤ 2).trans (Nat.le_add_right 2 (2^r))) hc₁,
    (Nat.le_add_right _ _).trans hc,hc₁,fun n hn => ?_⟩
  have h₁ : 2^(i:ℕ) ≤ (2:ℝ)^((i+1)*n) :=
    pow_le_pow_right₀ (by norm_num) (by nlinarith)
  have h₂ : 2^n ≤ (2:ℝ)^((i+1)*n) :=
    pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have h₃ : (n:ℝ)+1 ≤ 2^n := by exact_mod_cast (Nat.lt_two_pow_self (n := n))
  refine ⟨_,by linarith,h₂,by linarith,h₃.trans h₂,?_⟩
  refine (cost_product hr (by linarith) hk hl (by linarith) (by linarith)).trans ?_
  rw [← pow_mul]
  apply pow_le_pow_right₀ (by norm_num)
  rw [mul_right_comm]
  exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _)

#print axioms scale
end Mask
end Cyclic.Orders.Flag
end
