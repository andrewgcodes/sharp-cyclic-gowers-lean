import OrdersLowerExactFourRows

/-! The long precision occurs additively in the exponent for the
first radius only. The remaining exponents are at most a fixed
multiple of the packet size. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.HallProof
open Sharp (eps)
set_option autoImplicit false

def accuracy (n d : ℕ) := d + 16*width n + 3

lemma eps_lt_half {n : ℕ} (h : 2 ≤ n) : eps n < 1/2 :=
  (eps_le h).trans_lt (by norm_num [eps])

lemma eps_div (l n : ℕ) : eps l / ((2^n:ℕ):ℝ) = eps (l+n) := by
  rw [Nat.cast_pow,Nat.cast_ofNat,eps,eps,pow_add,← div_div]

lemma accuracy_ok (n d : ℕ) :
    3 * (2*eps (accuracy n d)) * ((↑(2^width n:ℕ) : ℝ))^3 < 1 := by
  rw [Nat.cast_pow,Nat.cast_ofNat,← pow_mul]
  have h : eps (accuracy n d) ≤ eps (width n*3+3) := eps_le (by unfold accuracy;omega)
  have hp : 0 < (2:ℝ)^(width n*3) := by positivity
  have he : 3 * (2*eps (width n*3+3)) * (2:ℝ)^(width n*3) < 1 := by
    rw [eps,pow_add]
    field_simp
    norm_num
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h (by norm_num)) (by norm_num)) hp.le) he

lemma accuracy_bound {q n d : ℕ} (hq : q ≤ 2^(16*width n)) :
    q*(2*eps (accuracy n d)) ≤ eps d := by
  have hq' : (q:ℝ) ≤ (2:ℝ)^(16*width n) := by exact_mod_cast hq
  apply (mul_le_mul_of_nonneg_right hq' (mul_nonneg (by norm_num) (eps_pos _).le)).trans
  rw [accuracy,eps,eps,pow_add,pow_add]
  field_simp
  norm_num

lemma width_budget {n : ℕ} (hn : 2 ≤ n) :
    n+1+16*width n ≤ 200000*n ∧ width n+width n ≤ 200000*n ∧
      18*width n+3 ≤ 200000*n := by
  unfold width denBits kernelBits biasBits
  omega

lemma first_budget {A t D : ℕ} (hA : 1 ≤ A) (ht : 2 ≤ t) :
    width (A*t^8) + accuracy (A*t^8) (D*t^10) + width (A*t^8) ≤ (D+200000*A)*t^10 := by
  have hn : 2 ≤ A*t^8 :=
    ht.trans ((Nat.le_self_pow (by decide : (8:ℕ) ≠ 0) t).trans (Nat.le_mul_of_pos_left _ hA))
  have h := (width_budget hn).2.2.trans
    (Nat.mul_le_mul_left 200000 (Nat.mul_le_mul_left A (Nat.pow_le_pow_right (by omega) (by decide : 8 ≤ 10))))
  rw [add_mul D, Nat.mul_assoc 200000 A]
  unfold accuracy
  omega

lemma passive_budget {A t : ℕ} (ht : 2 ≤ t) : A*t^10 ≤ (A*t^8)^2 := by
  rw [mul_pow,← pow_mul]
  exact Nat.mul_le_mul (Nat.le_self_pow (by decide) _)
    (Nat.pow_le_pow_right (by omega) (by decide))

#print axioms first_budget
end Cyclic.Orders.NearFour.Exact.HallProof
end
