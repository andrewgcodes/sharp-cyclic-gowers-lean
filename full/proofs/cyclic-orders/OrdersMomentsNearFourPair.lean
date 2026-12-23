import OrdersMomentsNearFourBasic

/-! The empirical rule chooses one fixed nonnegative mixture on each
fibre. Even an inaccurate sample cannot create a negative pairing. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Selector
open Finset
open scoped Classical BigOperators
set_option autoImplicit false

variable {I S Y : Type} [Fintype I] [Fintype S] [Fintype Y]

lemma pairing_eq (w : I → ℝ) (out : I → Y → ℂ) (f : Y → ℝ) :
    (𝔼 x, f x * combine w (fun i => out i x)) =
      (∑ i, w i * score f (out i)) / (1+∑ i, w i) := by
  simp only [combine,mul_div_assoc',mul_sum,← expect_div,expect_sum_comm,score,mul_expect]
  apply congrArg (· / (1 + ∑ i, w i))
  apply sum_congr rfl
  intro i _
  exact expect_congr rfl fun x _ => mul_left_comm _ _ _

theorem update_nonneg (m : ℕ) (η R : ℝ) (y : I → ℝ) (g : S → ℝ) (φ : I → S → ℂ)
    {out : I → Y → ℂ} {f : Y → ℝ} (h : ∀ i, 0 ≤ score f (out i)) :
    0 ≤ 𝔼 x, f x * update m η R y g φ (fun i => out i x) := by
  unfold update
  rw [pairing_eq]
  have hw := weights_nonneg m η R y g φ
  exact div_nonneg (sum_nonneg (fun i _ => mul_nonneg (hw i) (h i))) (denominator_pos hw).le

lemma pairing_lower {a P : ℝ} {w : I → ℝ} {f : Y → ℝ} {out : I → Y → ℂ}
    (ha : 0 ≤ a) (hw : ∀ i, 0 ≤ w i) (hp : 1 + ∑ i, w i ≤ P)
    (h : ∀ i, 0 ≤ score f (out i)) {u : Finset I}
    (hu : 1/6 ≤ ∑ i ∈ u, w i) (hc : ∀ i ∈ u, a ≤ score f (out i)) :
    a / (6 * P) ≤ 𝔼 x, f x * combine w (fun i => out i x) := by
  rw [pairing_eq,← div_div]
  have he : a / 6 ≤ ∑ i, w i * score f (out i) := by
    calc
      _ = 1/6 * a := by ring
      _ ≤ (∑ i ∈ u, w i) * a := mul_le_mul_of_nonneg_right hu ha
      _ = ∑ i ∈ u, w i * a := sum_mul _ _ _
      _ ≤ ∑ i ∈ u, w i * score f (out i) :=
        sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hc _ hi) (hw _)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => mul_nonneg (hw i) (h i)
  exact (div_le_div_of_nonneg_left (by positivity) (denominator_pos hw) hp).trans
    (div_le_div_of_nonneg_right he (denominator_pos hw).le)

#print axioms update_nonneg
#print axioms pairing_lower
end Cyclic.Orders.NearFour.Selector
end
