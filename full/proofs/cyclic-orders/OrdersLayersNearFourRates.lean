import OrdersLayersNearFourUpdate

/-! A polynomial number of bits in the candidate count costs only a
linear multiple of the incoming exponent in the correlation and
sensitivity. Only the progression length uses the larger exponent. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Sweep
open Sharp (eps)
open Selector
set_option autoImplicit false
variable {t b A C m n : ℕ}

def rateCost (A C : ℕ) := 2*C + 5*A + 50 + 2*(C+5)

lemma mass_floor (hn : 1 ≤ n) :
    eps ((2*A+4)*n) ≤ eps (A*n)^2/16 ∧ eps ((2*A+4)*n) ≤ eps (A*n)/4 := by
  have h₁ : A*n*2+4 ≤ (2*A+4)*n := by nlinarith only [hn]
  have h₂ : A*n+2 ≤ (2*A+4)*n := by omega
  constructor
  · refine (eps_le h₁).trans_eq ?_
    rw [← eps_pow,eps,pow_add]
    unfold eps
    norm_num
    ring
  refine (eps_le h₂).trans_eq ?_
  rw [eps,pow_add,eps]
  ring

lemma length_le (ht : 2 ≤ t) (hm : m ≤ C*t^(2*b+1)) :
    length m (A*t^b) ≤ 2^(rateCost A C*t^(2*b+1)) := by
  have h := Nat.mul_le_mul_left A (Nat.pow_le_pow_right (by omega : 0 < t)
    (show b ≤ 2*b+1 by omega))
  have h₀ := Nat.one_le_pow (2*b+1) t (by omega)
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  unfold rateCost
  rw [add_mul,add_mul,add_mul,mul_assoc 2 C,mul_assoc 5 A]
  omega

lemma bits_le (ht : 2 ≤ t) (hb : 1 ≤ b) (hm : m ≤ C*t^(2*b+1)) :
    (m:ℝ)+2 ≤ (2:ℝ)^((C+5)*t^b) := by
  have h : t ≤ t^b := Nat.le_self_pow (by omega) _
  have h₀ := Nat.one_le_pow (2*b+1) t (by omega)
  have h₁ : t^(2*b+1) ≤ 2^(3*t^b) := by
    rw [pow_succ,Nat.mul_comm 2 b,pow_mul,Nat.mul_comm 3,pow_mul]
    refine (Nat.mul_le_mul_left _ h).trans ?_
    rw [← pow_succ]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
  have h₂ : m+2 ≤ (C+2)*t^(2*b+1) := by rw [add_mul]; omega
  have h₃ : C+2+3*t^b ≤ (C+5)*t^b := by rw [add_mul]; nlinarith
  have hh : m+2 ≤ 2^((C+5)*t^b) := by
    refine h₂.trans ((Nat.mul_le_mul Nat.lt_two_pow_self.le h₁).trans ?_)
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) h₃
  exact_mod_cast hh

lemma shape_cost (hn : 1 ≤ n) (hm : (m:ℝ)+2 ≤ (2:ℝ)^((C+5)*n)) :
    (10:ℝ)^9 * ((m:ℝ)+2)^2 ≤ (2:ℝ)^((30+2*(C+5))*n) := by
  refine (mul_le_mul (by norm_num : (10:ℝ)^9 ≤ 2^30)
    (pow_le_pow_left₀ (by positivity) hm 2) (sq_nonneg _) (by positivity)).trans ?_
  rw [← pow_mul,← pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  nlinarith only [hn]

lemma gain_le (hn : 1 ≤ n) (hm : (m:ℝ)+2 ≤ (2:ℝ)^((C+5)*n)) :
    eps (rateCost A C*n) ≤ eps (C*n)*(1/2)*gain (eps (A*n)) m := by
  have h : C*n+1+A*n*5+(30+2*(C+5))*n ≤ rateCost A C*n := by
    unfold rateCost
    nlinarith only [hn]
  refine (eps_le h).trans ?_
  unfold gain
  rw [← eps_pow]
  unfold eps
  rw [pow_add,pow_add,pow_add,pow_one]
  refine le_trans (b := 1/((2:ℝ)^(C*n)*2*2^(A*n*5)*(10^9*((m:ℝ)+2)^2))) ?_ ?_
  · exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (shape_cost hn hm) (by positivity))
  apply le_of_eq
  field_simp

lemma lip_le {L : ℝ} (hn : 1 ≤ n) (hm : (m:ℝ)+2 ≤ (2:ℝ)^((C+5)*n))
    (hL : L ≤ (2:ℝ)^(C*n)) :
    sensitivity m (eps (A*n))*L ≤ (2:ℝ)^(rateCost A C*n) := by
  have he : (30+2*(C+5))*n+A*n+C*n ≤ rateCost A C*n := by
    unfold rateCost
    nlinarith only [hn]
  refine le_trans ?_ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) he)
  rw [pow_add,pow_add,sensitivity,eps,one_div,div_inv_eq_mul]
  have h : (10:ℝ)^7*((m:ℝ)+2)^2 ≤ (2:ℝ)^((30+2*(C+5))*n) :=
    (mul_le_mul_of_nonneg_right (by norm_num : (10:ℝ)^7 ≤ 10^9) (sq_nonneg _)).trans
      (shape_cost hn hm)
  refine le_trans (mul_le_mul_of_nonneg_left hL (by positivity)) ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity)) (by positivity)

#print axioms gain_le
#print axioms lip_le
end Cyclic.Orders.NearFour.Sweep
end
