import OrdersArityAccuracyReport

/-! A one-sided Fejér estimate for disk-valued
inputs. The norm square controls the sparse peak, while the
upper recurrence uses only positive powers of the same input. -/
noncomputable section
namespace Cyclic.Orders.Joint.Arity
open Gowers Finset
open Sharp (eps)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {n j : ℕ} {z : ℂ}


def diskSum (n : ℕ) (z : ℂ) := ∑ j ∈ range n, z^j

lemma diskSum_bound (hz : ‖z‖ ≤ 1) (n : ℕ) : ‖diskSum n z‖ ≤ (n:ℝ) := by
  refine (norm_sum_le _ _).trans ?_
  have h (i : ℕ) (_ : i ∈ range n) : ‖z^i‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hz
  simpa using sum_le_sum h

lemma diskSum_peak (hz : ‖z‖ ≤ 1) (he : (n:ℝ)*‖z-1‖ ≤ 1/2) :
    (n:ℝ)^2/4 ≤ ‖diskSum n z‖^2 := by
  have h (j) (hj : j ∈ range n) : (1:ℝ)/2 ≤ (z^j).re := by
    have hc : ‖z^j-1‖ ≤ 1/2 := by
      rw [← geom_sum_mul,norm_mul]
      exact (mul_le_mul_of_nonneg_right ((diskSum_bound hz j).trans
        (Nat.cast_le.mpr (mem_range.mp hj).le)) (norm_nonneg _)).trans he
    have ht := (Complex.abs_re_le_norm _).trans hc
    rw [Complex.sub_re,Complex.one_re] at ht
    linarith only [(abs_le.mp ht).1]
  have hs := sum_le_sum h
  rw [sum_const,card_range,nsmul_eq_mul,← Complex.re_sum] at hs
  have hv : (n:ℝ)*(1/2) ≤ ‖diskSum n z‖ := hs.trans (Complex.re_le_norm _)
  exact (show (n:ℝ)^2/4 = (n*(1/2:ℝ))^2 by ring).le.trans
    (pow_le_pow_left₀ (by positivity) hv 2)

lemma diskSum_step (hz : ‖z‖ ≤ 1) (n : ℕ) :
    ‖diskSum (n+1) z‖^2 ≤ ‖diskSum n z‖^2 + 1 + 2*(∑ j ∈ range n, (z^(j+1)).re) := by
  have h : diskSum (n+1) z = 1 + diskSum n z*z := by
    rw [diskSum,sum_range_succ',pow_zero,diskSum,sum_mul,add_comm]
    simp only [pow_succ]
  have e : ‖diskSum n z*z‖ ≤ ‖diskSum n z‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) hz
  have a : (∑ j ∈ range n, (z^(j+1)).re) = (diskSum n z*z).re := by
    simp only [diskSum,sum_mul,Complex.re_sum,pow_succ]
  have b (u : ℂ) : ‖1+u‖^2 = ‖u‖^2+1+2*u.re := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
      Complex.one_re,Complex.one_im]
    ring
  rw [a,h,b]
  exact add_le_add (add_le_add (pow_le_pow_left₀ (norm_nonneg _) e 2) le_rfl) le_rfl

#print axioms diskSum_bound
#print axioms diskSum_peak
#print axioms diskSum_step

end Cyclic.Orders.Joint.Arity
end
