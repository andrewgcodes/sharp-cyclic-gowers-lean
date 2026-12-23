import OrdersCatalogueBudget

/-! Both bounds are independent of the later fine-coordinate
cutoff and all catalogue choices. -/
noncomputable section
namespace Cyclic.Orders.Joint.Catalogue
open Finset
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {B J n k : ℕ}
variable {d H u v : ℕ}

lemma polynomial {A D : ℝ} (ha : 1 ≤ A) (_hd : 0 ≤ D) (h : D ≤ A) :
    (1+6*(A^22+1))*A^12300 + (96*D+12)*(A^22+1)*A^12330 ≤
      A^12353*2^10 := by
  have hp := one_le_pow₀ ha (n:=22)
  have h₁ : 1+6*(A^22+1) ≤ 13*A^22 := by linarith
  have h₂ : 96*D+12 ≤ 108*A := by linarith
  have h₃ : A^22+1 ≤ 2*A^22 := by linarith
  have h₀ : 0 ≤ A := by linarith
  calc
    _ ≤ (13*A^22)*A^12331 + (108*A)*(2*A^22)*A^12330 := by
      apply add_le_add
      · exact mul_le_mul h₁ (pow_le_pow_right₀ ha (by decide)) (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul h₂ h₃ (by positivity) (by positivity)) (by positivity)
    _ = A^12353*229 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by norm_num) (by positivity)

lemma radius_le (hd : d ≤ 2^n) :
    radius (Fin d) (width n) (Chart.scalar (2^n)) (2^(8*H)) ≤
      2^(12353*n+8*H+10) := by
  rw [radius_eq,← Nat.cast_add_one (width n),width_succ,Chart.scalar,← add_mul,
    show 12353*n+8*H+10=n*12353+10+8*H by omega,
    pow_add _ (n*12353+10),pow_add _ (n*12353) 10,pow_mul _ n 12353]
  push_cast
  rw [← pow_mul _ 2 11]
  exact mul_le_mul_of_nonneg_right (polynomial (one_le_pow₀ (by norm_num)) (Nat.cast_nonneg _)
    (by exact_mod_cast hd)) (by positivity)

lemma retain {x : ℝ} (hn : 2 ≤ n) (hk : 90*n ≤ k)
    (h : (2*rate (width n))^2 -
      waste (Index (width n) (count n)) (1/(1+count n*rate (width n))) (eps k)
      ≤ (order (width n):ℝ)*x) :
    eps (12307*n) ≤ x := by
  have hh := waste_le hn hk
  have ho : (order (width n):ℝ) = ((2:ℝ)^n)^12305 := by
    rw [order_eq,width_succ,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat]
  rw [ho,rate_width] at h
  rw [rate_width] at hh
  apply le_of_mul_le_mul_left _ (by positivity : 0 < ((2:ℝ)^n)^12305)
  rw [show 12307*n = n*12305+n*2 by omega,eps,pow_add,pow_mul,pow_mul]
  have he : ((2:ℝ)^n)^12305 * (1/(((2:ℝ)^n)^12305*((2:ℝ)^n)^2)) = eps n^2 := by
    unfold eps
    field_simp
  rw [he]
  linarith only [hh,h,sq_nonneg (eps n)]

#print axioms retain
#print axioms radius_le
end Cyclic.Orders.Joint.Catalogue
end
