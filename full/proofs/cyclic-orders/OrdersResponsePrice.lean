import OrdersResponseSeed

/-! Loss in ambient triple density depends only on the number of
replicas and the initial density. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open NearFour (Freiman Separate)
open Sharp (eps)
open scoped Classical Pointwise BigOperators
set_option autoImplicit false

variable {k n : ℕ}

def pay (k : ℕ) := 1 + 66*(k+1) + (270+k)*k

lemma small_bound (hn : 1 ≤ n) : eps ((74+k)*n) ≤ small n k := by
  have h₁ : 200*((k:ℝ)+1) ≤ (2:ℝ)^(8+k) := by
    rw [pow_add]
    have hc : (k:ℝ)+1 ≤ (2:ℝ)^k := by exact_mod_cast Nat.lt_two_pow_self (n:=k)
    exact mul_le_mul (by norm_num) hc (by positivity) (by norm_num)
  have h₂ : 64*n+2+(8+k) ≤ (74+k)*n := by
    rw [add_mul]
    have := Nat.le_mul_of_pos_right k hn
    omega
  apply (eps_le h₂).trans
  rw [Ordered.eps_add',show eps (8+k) = 1/(2:ℝ)^(8+k) from rfl,mul_one_div]
  exact div_le_div_of_nonneg_left (eps_pos _).le (by positivity) h₁

lemma price_bound (hn : 1 ≤ n) : eps ((270+k)*n) ≤ price n k := by
  have he : 64*n+2 + (74+k)*n + (64*n+1+(64*n+1)) ≤ (270+k)*n := by
    rw [add_mul 74,add_mul 270]; omega
  apply (eps_le he).trans
  rw [Ordered.eps_add',Ordered.eps_add' (64*n+2),Ordered.eps_add' (64*n+1) (64*n+1),price]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (small_bound hn) (eps_pos _).le)
    (mul_nonneg (eps_pos _).le (eps_pos _).le)

theorem retained_bound (hn : 1 ≤ n) : eps (pay k*n) ≤ retained n k := by
  have he : 1+(64*n+2)*(k+1)+(270+k)*n*k ≤ pay k*n := by
    have h := Nat.mul_le_mul_right (k+1) (show 64*n+2 ≤ 66*n by omega)
    unfold pay
    nlinarith only [h,hn]
  apply (eps_le he).trans
  rw [Ordered.eps_add',Ordered.eps_add',eps_pow,eps_pow,retained,
      show eps 1 = 1/2 by norm_num [eps]]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (eps_pos _).le (price_bound hn) _)
    (mul_nonneg (by norm_num) (pow_nonneg (eps_pos _).le _))

#print axioms retained_bound
end Cyclic.Orders.Joint.Response
end
