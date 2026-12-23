import OrdersChartSuccess

/-! Exact exponents for the common multiplier. -/
noncomputable section
namespace Cyclic.Orders.Joint.Chart.Data
open Finset
open Sharp (eps)
open Catalogue (rate width count rate_width count_rate count_width width_succ)
open scoped Classical BigOperators
set_option autoImplicit false
variable {n k r v m : ℕ}
open Gradient (height wide three)

theorem mult_eq (n : ℕ) :
    mult (width n+1) (detectSize n) = 2^(282*n) := by
  rw [mult,width_succ,detectSize,three,← pow_mul,← pow_add,← pow_add,← pow_add]
  congr 1
  omega

lemma height_eq (n : ℕ) : height (2^n) = 2^(615*n) := by
  rw [height,Gradient.wide]
  simp only [three,← pow_add,← pow_mul]
  congr 1
  omega

lemma size_eq (n : ℕ) : size (width n+1) (detectSize n) = 2^(173431*n) := by
  rw [size,mult_eq,height_eq,width_succ,← pow_add]
  congr 1
  omega

theorem box_exp (n : ℕ) :
    boxOrder (size (width n+1) (detectSize n)) (precisionSize n) = 2^(1040706*n+12) := by
  rw [boxOrder,size_eq,precisionSize,← pow_add,← pow_add,← pow_mul]
  congr 1
  omega

theorem common_mass {ρ : ℝ}
    (h : densityPrice n ^ 2/2 ≤
      (boxOrder (size (width n+1) (detectSize n)) (precisionSize n):ℝ)*ρ) :
    eps (1040746*n+13) ≤ ρ := by
  rw [collision_price,box_exp,Nat.cast_pow,Nat.cast_ofNat] at h
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^(1040706*n+12))
  rw [show 1040746*n+13=(1040706*n+12)+(40*n+1) by omega,eps,pow_add _ (1040706*n+12)]
  apply le_trans _ h
  unfold eps
  exact le_of_eq (by field_simp)

#print axioms common_mass
end Cyclic.Orders.Joint.Chart.Data
end
