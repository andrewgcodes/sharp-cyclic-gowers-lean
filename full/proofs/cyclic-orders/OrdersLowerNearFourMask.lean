import OrdersLowerNearFourBohr

/-! Masks for the individual observations. The exponent makes room
for both the support expansion of the convolution powers and all
translations tested against the difference law. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open MaskProof
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false

namespace MaskProof

def budget (a n : ℕ) : ℕ := 2^((2*a+4)*n)
def precision (a : ℕ) : ℕ := 3*a+15

lemma budget_large (a n : ℕ) (hn : 2 ≤ n) :
    (2:ℝ)^n < (budget a n:ℝ)*(eps (a*n)^2/16) := by
  have he : (budget a n:ℝ)*(eps (a*n)^2/16) = (2:ℝ)^(4*n)/16 := by
    rw [budget,eps,Nat.cast_pow,Nat.cast_ofNat,add_mul,mul_assoc,show 2*(a*n)=a*n*2 by ring,
      pow_add,pow_mul]
    field_simp
  rw [he,lt_div_iff₀ (by norm_num : (0:ℝ) < 16)]
  rw [show (16:ℝ) = 2^4 by norm_num,← pow_add]
  exact pow_lt_pow_right₀ (by norm_num) (by omega)

lemma support_small {n r a : ℕ} (hn : 2 ≤ n) (hr : r ≤ 2^(a*n)) :
    ((r*(budget a n+budget a n):ℕ):ℝ) * eps (precision a*n) ≤ eps (10*n) := by
  have h : r*(budget a n+budget a n) * 2^(10*n) ≤ 2^(precision a*n) := by
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hr)).trans ?_
    rw [← Nat.mul_two,budget,← pow_succ,← pow_add,← pow_add,precision]
    apply Nat.pow_le_pow_right (by decide)
    nlinarith
  rw [eps,eps,mul_one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast h

end MaskProof

theorem fourier_mask : FourierMask := by
  intro a _
  refine ⟨precision a,by unfold precision;omega,?_⟩
  intro n r hn hr G _ _ hg D
  have he : 0 < eps (a*n) := by unfold eps; positivity
  have hd : 0 ≤ eps (precision a*n) := by unfold eps; positivity
  obtain ⟨V,hv,ht⟩ := bohr_law D hd he (hg.trans_lt (budget_large a n hn))
  refine ⟨V,fun w hw x hx => (hv r w hw x hx).trans (support_small hn hr),?_⟩
  intro w hw y
  exact (fourier_shift _ _ _).trans (ht w hw)

#print axioms MaskProof.budget_large
#print axioms MaskProof.support_small
#print axioms fourier_mask
end Cyclic.Orders.NearFour
end
