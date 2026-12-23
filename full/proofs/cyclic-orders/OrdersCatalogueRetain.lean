import OrdersCataloguePrecision

/-! Dyadic parameter substitution. -/
noncomputable section
namespace Cyclic.Orders.Joint.Catalogue
open Finset
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {B J n k : ℕ}
variable {d H u v : ℕ}

theorem input_mass (h : v+u+u+2 ≤ n) {x : ℝ} (hx : eps v ≤ x) :
    2*rate (width n)+2*rate (width n) ≤ x*eps u*eps u := by
  rw [rate_width,← add_mul,show (2:ℝ)+2=2^2 by norm_num]
  have h₁ : 2^2 * eps (v+u+u+2) = eps v * eps u * eps u := by
    unfold eps
    simp only [pow_add]
    field_simp
  refine le_trans (mul_le_mul_of_nonneg_left (eps_le h) (by positivity)) ?_
  rw [h₁]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hx (eps_pos _).le)
    (eps_pos _).le

theorem large (hd : d ≤ u) (hn : u+10 ≤ n) : 1000*d ≤ 2^n := by
  have he : d ≤ 2^u := hd.trans Nat.lt_two_pow_self.le
  apply le_trans _ (Nat.pow_le_pow_right (show 0 < 2 by decide) hn)
  rw [pow_add,mul_comm]
  exact Nat.mul_le_mul he (by decide)

lemma linear (n : ℕ) : order (width n) = 2^(12305*n) := by
  rw [order_eq,width_succ,← pow_mul,Nat.mul_comm]

end Cyclic.Orders.Joint.Catalogue
end
