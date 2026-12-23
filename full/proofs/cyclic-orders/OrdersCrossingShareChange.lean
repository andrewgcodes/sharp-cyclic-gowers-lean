import OrdersCrossingBiasChange

/-! Multiply by the sum of the two denominators. This
symmetric comparison cancels the cardinality of the list
when the resulting inequality is summed. -/
noncomputable section
namespace Cyclic.Orders.Joint.Crossing
open Finset Gowers
open Arity (clockDiff)
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
variable {I : Type} [Fintype I] {δ : ℝ}
variable {z w : I → ℂ}


variable [Nonempty I]

lemma share_clear (B : ℕ) (z : I → ℂ) (i : I) :
    totalBias B z * share B z i = bias B z i := by
  rw [share,mul_div_cancel₀ _ (total_pos B z).ne']

lemma share_cross (B : ℕ) (z w : I → ℂ) (i : I) :
    (totalBias B z + totalBias B w) * |share B z i - share B w i| ≤
      2 * |bias B z i - bias B w i| +
      |totalBias B w - totalBias B z| * (share B z i + share B w i) := by
  have he : (totalBias B z + totalBias B w) * (share B z i - share B w i) =
      2 * (bias B z i - bias B w i) +
      (totalBias B w - totalBias B z) * (share B z i + share B w i) := by
    rw [← share_clear B z i,← share_clear B w i]
    ring
  have hs := add_nonneg (share_nonneg B z i) (share_nonneg B w i)
  have hm := add_pos (total_pos B z) (total_pos B w)
  have ha := congrArg abs he
  rw [abs_mul,abs_of_pos hm] at ha
  rw [ha]
  refine (abs_add_le _ _).trans_eq ?_
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_mul,abs_of_nonneg hs]

theorem share_change (B : ℕ) (hδ : 0 ≤ δ) (h : ∀ i, ‖z i-w i‖ ≤ δ) :
    (∑ i, |share B z i - share B w i|) ≤ 4*B*δ := by
  have hm : |totalBias B w - totalBias B z| ≤ ∑ i, |bias B z i - bias B w i| := by
    rw [abs_sub_comm,totalBias,totalBias,← sum_sub_distrib]
    exact abs_sum_le_sum_abs _ _
  have hs := sum_le_sum (s:=univ) fun i _ => share_cross B z w i
  rw [← mul_sum,sum_add_distrib,← mul_sum,← mul_sum,sum_add_distrib,
    share_sum,share_sum] at hs
  apply le_of_mul_le_mul_left _ (add_pos (total_pos B z) (total_pos B w))
  linarith only [hs,hm,total_change B hδ h]

#print axioms share_clear
#print axioms share_cross
#print axioms share_change

end Cyclic.Orders.Joint.Crossing
end
