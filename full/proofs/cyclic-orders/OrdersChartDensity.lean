import OrdersChartCoefficients

/-! Uniform polynomial choices for catalogue, detection and
interpolation. These choices precede the short-period cutoff.
Their density costs are independent of the error radius. -/
noncomputable section
namespace Cyclic.Orders.Joint.Chart.Data
open Finset
open Sharp (eps)
open Catalogue (rate width count rate_width count_rate count_width width_succ)
open scoped Classical BigOperators
set_option autoImplicit false
variable {n k r v m : ℕ}

def detectSize (n : ℕ) := 2^(93*n)
def precisionSize (n : ℕ) := 2^(40*n+4)
def densityPrice (n : ℕ) := eps (20*n)

lemma ratio (n : ℕ) :
    (Gradient.three (width n+1):ℝ)/detectSize n = eps (90*n) := by
  rw [Gradient.three,width_succ,detectSize,eps]
  push_cast
  rw [div_eq_div_iff (by positivity) (by positivity),one_mul,
    ← pow_add,← pow_add,← pow_add]
  congr 1
  omega

lemma collision_price (n : ℕ) :
    densityPrice n ^ 2 / 2 = eps (40*n+1) := by
  rw [densityPrice,← eps_pow,show 20*n*2=40*n by omega,eps,eps,pow_succ]
  field_simp

lemma base_small (n : ℕ) :
    3 * rate (precisionSize n) ≤ densityPrice n ^ 2 / 2 := by
  rw [rate,precisionSize,collision_price,eps]
  push_cast
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),
    pow_add _ (40*n) 4,pow_succ]
  linarith only [show 0 < (2:ℝ)^(40*n) by positivity]

lemma price_index (n : ℕ) :
    Counting.size (Catalogue.Index (width n) (count n)) * densityPrice n =
      eps n ^ 2 := by
  rw [count_width,densityPrice,eps,eps,Nat.mul_comm 20 n,pow_mul]
  field_simp

lemma price_margin (n : ℕ) :
    1/(1+count n*rate (width n)) ≤ eps n ^ 2 := by
  apply le_trans (count_rate n _ rfl)
  rw [eps,div_pow,one_pow]
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (by decide))

#print axioms ratio
#print axioms price_index
end Cyclic.Orders.Joint.Chart.Data
end
