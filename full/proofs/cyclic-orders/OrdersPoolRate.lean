import OrdersPoolCapture

/-! Enlarging the polynomial horizon changes only constants.
The number of samples is fixed by b and the exponent remains
two powers of the bit scale times one power of t. -/
noncomputable section
namespace Cyclic.Orders.Joint.Pool
open Finset
open NearFour (convPow pinsker)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false
variable {G : Type} [AddCommGroup G] [Fintype G]
variable {t b A C J : ℕ}

def stretch (A : ℕ) := 2*A+2

def price (A C b : ℕ) := C*stretch A^b*(1+A*stretch A)

lemma price_pos (hC : 1 ≤ C) (A b : ℕ) : 1 ≤ price A C b := by
  exact Nat.mul_pos (Nat.mul_pos hC (Nat.one_le_pow b _ (by unfold stretch;omega))) (by omega)

lemma width_bound (A C : ℕ) {d : ℕ} (ht : 2 ≤ t) (hd : d ≤ A*t^b) :
    C*(stretch A*t)^b*(1+0+d*(stretch A*t)) ≤ price A C b*t^(2*b+1) := by
  have h₀ := Nat.one_le_pow (b+1) t (by omega)
  have he : 1+0+d*(stretch A*t) ≤ (1+A*stretch A)*t^(b+1) := by
    rw [add_zero,add_mul,one_mul]
    exact Nat.add_le_add h₀ ((Nat.mul_le_mul_right _ hd).trans_eq (by rw [pow_succ];ring))
  apply (Nat.mul_le_mul_left _ he).trans_eq
  rw [price,mul_pow,show 2*b+1=b+(b+1) by omega,pow_add t b (b+1)]
  ring

lemma stretch_ge (A : ℕ) (hb : 1 ≤ b) (t : ℕ) :
    stretch A*t^b ≤ (stretch A*t)^b := by
  rw [mul_pow]
  exact Nat.mul_le_mul_right _ (by
    simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < stretch A by unfold stretch;omega) hb)

lemma budget (hb : 1 ≤ b) (ht : 2 ≤ t)
    (hc : (324*C+1)*t^(2*b+1) ≤ 2^t) (hJ : J ≤ C*t^(2*b+1)) (A : ℕ) :
    324*J*((2:ℕ)^(A*t^b))^2 < 2^((stretch A*t)^b-1) := by
  have h₀ := Nat.one_le_pow (2*b+1) t (by omega)
  have hh : t ≤ t^b := by simpa using Nat.pow_le_pow_right (show 0 < t by omega) hb
  have h₁ : 324*J < 2^t := by
    have h' := Nat.mul_le_mul_left 324 hJ
    rw [add_mul,one_mul,mul_assoc 324] at hc
    omega
  apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h₁ (by positivity))
  rw [← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have h := stretch_ge A hb t
  rw [stretch,add_mul,mul_assoc 2 A] at h
  rw [stretch]
  omega

lemma half {n : ℕ} (hn : 1 ≤ n) : 2^(n-1)+1 ≤ (2:ℕ)^n := by
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hn
  rw [hj,add_comm 1,Nat.add_sub_cancel,pow_succ]
  have : 1 ≤ (2:ℕ)^j := Nat.one_le_two_pow
  omega

#print axioms budget
end Cyclic.Orders.Joint.Pool
end
