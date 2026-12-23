import OrdersCrossingWeights

/-! If one score reaches twice the cutoff, the total
normalized contribution keeps at least half the squared
cutoff. The exponent enters only through the displayed
comparison of powers. -/
noncomputable section
namespace Cyclic.Orders.Joint.Crossing
open Finset Gowers
open Arity (clockDiff)
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
variable {I : Type} [Fintype I] {δ : ℝ}


def separates (M B : ℕ) (δ : ℝ) := 2*(M:ℝ)*(1+δ)^B ≤ (1+2*δ)^B

omit [Fintype I] in
lemma bias_loss (B : ℕ) (z : I → ℂ) (hδ : 0 ≤ δ) (i : I) :
    δ^2*bias B z i ≤ bias B z i * ‖z i‖^2 + δ^2*(1+δ)^B := by
  by_cases h : δ ≤ ‖z i‖
  · rw [mul_comm (δ^2) (bias B z i)]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ h 2)
      (bias_pos B z i).le).trans (le_add_of_nonneg_right (by positivity))
  refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg (bias_pos B z i).le (sq_nonneg _)))
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl (le_of_not_ge h)) B) (sq_nonneg _)

theorem aligned_gain [Nonempty I] {B : ℕ} {z : I → ℂ} (hδ : 0 ≤ δ)
    (hb : separates (Fintype.card I) B δ) {k : I} (hk : 2*δ ≤ ‖z k‖) :
    δ^2/2 ≤ (∑ i, aligned B z i * z i).re := by
  have ht : 2*(Fintype.card I:ℝ)*(1+δ)^B ≤ totalBias B z := by
    refine le_trans hb ?_
    refine le_trans ?_ (single_le_sum (f:=bias B z) (fun i _ => (bias_pos B z i).le)
      (mem_univ k))
    exact pow_le_pow_left₀ (by positivity) (add_le_add le_rfl hk) B
  have hs := sum_le_sum (s:=univ) fun i _ => bias_loss B z hδ i
  rw [← mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at hs
  have he : (∑ i, share B z i * ‖z i‖^2) =
      (∑ i, bias B z i * ‖z i‖^2) / totalBias B z := by
    simp only [share,div_mul_eq_mul_div, sum_div]
  rw [aligned_pairing,he,le_div_iff₀ (total_pos B z)]
  have hm := mul_le_mul_of_nonneg_left ht (sq_nonneg δ)
  unfold totalBias at hm ⊢
  linarith only [hs,hm]

#print axioms bias_loss
#print axioms aligned_gain

end Cyclic.Orders.Joint.Crossing
end
