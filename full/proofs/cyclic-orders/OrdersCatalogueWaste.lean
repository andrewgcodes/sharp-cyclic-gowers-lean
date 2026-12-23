import OrdersCatalogueOrder

/-! The error allowance in the occurrence test pays for both
catalogue failures and all actual choices of a written word. -/
noncomputable section
namespace Cyclic.Orders.Joint.Catalogue
open Finset
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {B J n k : ℕ}

lemma count_rate (n : ℕ) (A : ℝ) (ha : A = 2^n) :
    1/(1+count n * rate (width n)) ≤ 1/A^15 := by
  have hp : 0 < A := by rw [ha];positivity
  rw [rate_width,count,eps,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,← ha]
  apply one_div_le_one_div_of_le (by positivity)
  rw [← div_eq_mul_one_div,show A^16 / A = A^15 by field_simp]
  exact le_add_of_nonneg_left zero_le_one

lemma cost_three {I : Type} [Fintype I] {δ τ : ℝ}
    {A : ℝ} (hA : 1 ≤ A) (hi : Counting.size I = A^18)
    (hδ : δ ≤ 1/A^15) (hτ : τ ≤ 1/A^90) :
    loss₃ I δ τ ≤ 4*(1/A^15) ∧ loss₅ I δ τ ≤ 5*(1/A^15) := by
  have h : 0 < A := zero_lt_one.trans_le hA
  have bound (x : ℝ) (hx : 0 ≤ x) (he : x ≤ A^75) : x*τ ≤ 1/A^15 := by
    apply (mul_le_mul_of_nonneg_left hτ hx).trans
    apply (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ 1/A^90)).trans_eq
    field_simp
  have h₁ : Counting.size (I × I × I) = A^54 := by
    simp only [Counting.size_prod,hi]
    ring
  have h₂ : Counting.size (I × I × I × I) = A^72 := by
    simp only [Counting.size_prod,hi]
    ring
  unfold loss₃ loss₅
  rw [h₁,h₂]
  constructor
  · linarith only [hδ,bound (A^54) (by positivity) (pow_le_pow_right₀ hA (by decide))]
  linarith only [hδ,bound (A^72) (by positivity) (pow_le_pow_right₀ hA (by decide))]

theorem waste_le (hn : 2 ≤ n) (hk : 90*n ≤ k) :
    waste (Index (width n) (count n)) (1/(1+count n*rate (width n))) (eps k) ≤
      eps n ^ 2 := by
  have ha : (4:ℝ) ≤ 2^n :=
    (show (4:ℝ) = 2^2 by norm_num).le.trans (pow_le_pow_right₀ (by norm_num) hn)
  have he : eps k ≤ 1/((2:ℝ)^n)^90 := by
    rw [← pow_mul,Nat.mul_comm n 90]
    exact eps_le hk
  obtain ⟨h₁,h₂⟩ := cost_three (by linarith only [ha] : 1 ≤ (2:ℝ)^n)
    (count_width n) (count_rate n _ rfl) he
  have hp : (8420:ℝ) ≤ ((2:ℝ)^n)^13 :=
    (show (8420:ℝ) ≤ 4^13 by norm_num).trans (pow_le_pow_left₀ (by norm_num) ha _)
  have hb : (8420:ℝ) * (1/((2:ℝ)^n)^15) ≤ eps n ^ 2 := by
    apply (mul_le_mul_of_nonneg_right hp (by positivity)).trans_eq
    unfold eps
    field_simp
  unfold waste
  linarith only [h₁,h₂,hb]

#print axioms waste_le
end Cyclic.Orders.Joint.Catalogue
end
