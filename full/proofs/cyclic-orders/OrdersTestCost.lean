import OrdersTestFlat

/-! The walk length is a polynomial in the inverse requested
precision and the allowed growth exponent. -/
noncomputable section
namespace Cyclic.Orders.Joint.Test
open Finset
open Sharp (Grid Z phase)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {m n M J : ℕ} {I X W : Type} [Fintype X] [Fintype W]
variable {k s : ℕ}
open Sharp (eps)

def depth (k s : ℕ) := 2^(3*k+2*s+14)
def horizon (k s : ℕ) := 4*k+2*s+16
def tol (k s : ℕ) := eps (k+s+4)

theorem weight_cost (h : n ≤ 2^k) :
    64*(n:ℝ) ≤ depth k s * (tol k s)^2 := by
  apply le_trans (mul_le_mul_of_nonneg_left
    (show (n:ℝ) ≤ 2^k by exact_mod_cast h) (by norm_num : (0:ℝ) ≤ 64))
  rw [depth,tol,eps,Nat.cast_pow,Nat.cast_ofNat,
    show 3*k+2*s+14=(6+k)+(k+s+4)*2 by omega,pow_add _ (6+k),pow_mul,
    div_pow,one_pow]
  rw [pow_add _ 6 k]
  exact le_of_eq (by field_simp;ring)

theorem tolerance_cost (h : n ≤ 2^k) :
    (2+(n:ℝ))*(2*tol k s)+tol k s ≤ eps s := by
  have hn : (n:ℝ) ≤ 2^k := by exact_mod_cast h
  have he : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
  have hu : (2+(n:ℝ))*2+1 ≤ 2^k*(2:ℝ)^4 := by linarith
  rw [← mul_assoc,← add_one_mul]
  refine (mul_le_mul_of_nonneg_right hu (eps_pos _).le).trans_eq ?_
  unfold eps
  rw [pow_add,pow_add]
  field_simp

theorem length_cost (h : n ≤ 2^k) :
    depth k s*n+1+(depth k s*n+1) ≤ 2^horizon k s := by
  have hh := Nat.mul_le_mul_left (depth k s) h
  rw [depth,← pow_add] at hh
  have hp : 1 ≤ 2^(3*k+2*s+14+k) := Nat.one_le_pow _ _ (by decide)
  rw [depth,horizon,show 4*k+2*s+16=3*k+2*s+14+k+2 by omega,pow_add _ (3*k+2*s+14+k)]
  omega

#print axioms length_cost
end Cyclic.Orders.Joint.Test
end
