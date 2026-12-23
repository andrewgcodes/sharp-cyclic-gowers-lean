import OrdersNearFourDefs
import Mathlib.Analysis.SpecialFunctions.Exp

/-! A one-sided relative bound. Adding these bounds in the two
directions lets us normalize globally without a smallness threshold. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Selector
open Finset
open scoped Classical
set_option autoImplicit false

def Loss (r τ x y : ℝ) := x - y ≤ r * (x + τ)

namespace Loss
variable {r s τ a b x y : ℝ}

lemma mono (h : Loss r τ x y) (hrs : r ≤ s) (hx : 0 ≤ x) (ht : 0 ≤ τ) :
    Loss s τ x y := le_trans h (mul_le_mul_of_nonneg_right hrs (add_nonneg hx ht))

lemma exp (h : a - b ≤ r) : Loss r 0 (Real.exp a) (Real.exp b) := by
  have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (b-a)) (Real.exp_pos a).le
  rw [← Real.exp_add,sub_add_cancel] at he
  unfold Loss
  rw [add_zero]
  linarith only [he,mul_le_mul_of_nonneg_right h (Real.exp_pos a).le]

lemma taper (hr : 0 ≤ r) (ht : 0 ≤ τ) (h : a - b ≤ r) :
    Loss r τ (max (Real.exp a - τ) 0) (max (Real.exp b - τ) 0) := by
  unfold Loss
  rcases le_total (Real.exp a - τ) 0 with hx|hx
  · rw [max_eq_right hx]
    exact le_trans (sub_nonpos.mpr (le_max_right _ _)) (mul_nonneg hr (by positivity))
  rw [max_eq_left hx,sub_add_cancel]
  have he := exp h
  unfold Loss at he
  rw [add_zero] at he
  linarith only [he,le_max_left (Real.exp b - τ) 0]

lemma product (ha : Loss r τ a b) (hx : Loss s 0 x y) (hr : 0 ≤ r)
    (hs : 0 ≤ s) (ht : 0 ≤ τ) (ha₀ : 0 ≤ a) (hb₀ : 0 ≤ b)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) :
    Loss (r+s) τ (a*x) (b*y) := by
  unfold Loss at *
  rw [add_zero] at hx
  have h₁ : (a-b)*x ≤ r*(a*x+τ) := by
    refine (mul_le_mul_of_nonneg_right ha hx₀).trans ?_
    rw [mul_assoc,add_mul]
    exact mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_of_le_one_right ht hx₁)) hr
  have h₂ : a*(x-y) ≤ s*(a*x+τ) := by
    refine (mul_le_mul_of_nonneg_left hx ha₀).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ht) hs
  rw [add_mul]
  rcases le_total b a with hab|hab
  · have h₃ : b*(x-y) ≤ s*(a*x+τ) := by
      rcases le_total y x with he|he
      · exact (mul_le_mul_of_nonneg_right hab (sub_nonneg.mpr he)).trans h₂
      exact (mul_nonpos_of_nonneg_of_nonpos hb₀ (sub_nonpos.mpr he)).trans (by positivity)
    linarith only [h₁,h₃]
  linarith only [h₂,mul_le_mul_of_nonneg_right hab hy₀,show 0 ≤ r*(a*x+τ) by positivity]

lemma reciprocal (ha : 1 ≤ a) (hb : 1 ≤ b) (h : Loss r 0 b a) :
    Loss r 0 a⁻¹ b⁻¹ := by
  have ha' : 0 < a := by linarith
  have hb' : 0 < b := by linarith
  unfold Loss at *
  rw [add_zero] at h ⊢
  field_simp
  linarith only [h]

lemma sum_tail {I : Type} [Fintype I] {x y : I → ℝ} (hr : 0 ≤ r)
    (ht : (Fintype.card I : ℝ)*τ ≤ 1) (h : ∀ i, Loss r τ (x i) (y i)) :
    Loss r 0 (1 + ∑ i, x i) (1 + ∑ i, y i) := by
  have he := sum_le_sum (s := univ) (fun i _ => h i)
  simp only [sum_sub_distrib,← mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at he
  unfold Loss
  rw [add_sub_add_left_eq_sub,add_zero,add_comm (1:ℝ)]
  exact he.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ht) hr)

#print axioms reciprocal
#print axioms product
#print axioms sum_tail
end Loss
end Cyclic.Orders.NearFour.Selector
end
