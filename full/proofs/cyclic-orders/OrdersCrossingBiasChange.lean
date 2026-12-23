import OrdersCrossingDyadic

/-! The unnormalized weights have a relative error bound.
The positive baseline in each weight gives this bound even
when one score vanishes. -/
noncomputable section
namespace Cyclic.Orders.Joint.Crossing
open Finset Gowers
open Arity (clockDiff)
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
variable {I : Type} [Fintype I] {δ : ℝ}
variable {z w : I → ℂ}


lemma power_difference (B : ℕ) {a b : ℝ} (ha : 1 ≤ a) (hb : 0 ≤ b)
    (hd : a-b ≤ δ) (hδ : 0 ≤ δ) :
    a^B-b^B ≤ B*δ*a^B := by
  have h0 : 0 ≤ a := zero_le_one.trans ha
  by_cases h : a ≤ b
  · exact (sub_nonpos.mpr (pow_le_pow_left₀ h0 h B)).trans (by positivity)
  have hba := le_of_not_ge h
  induction B with
  | zero => simp
  | succ B ih =>
    have hd' : a-b ≤ δ*a := hd.trans (le_mul_of_one_le_right hδ ha)
    have hi := (mul_le_mul_of_nonneg_left ih hb).trans
      (mul_le_mul_of_nonneg_right hba (by positivity))
    have hj := mul_le_mul_of_nonneg_right hd' (pow_nonneg h0 B)
    rw [pow_succ,pow_succ,Nat.cast_succ]
    linarith only [hi,hj]

omit [Fintype I] in
lemma bias_diff (B : ℕ) (hδ : 0 ≤ δ) (h : ∀ i, ‖z i-w i‖ ≤ δ) (i : I) :
    |bias B z i - bias B w i| ≤ B*δ*(bias B z i + bias B w i) := by
  have he := (norm_sub_norm_le (z i) (w i)).trans (h i)
  have he' := norm_sub_norm_le (w i) (z i)
  rw [norm_sub_rev] at he'
  have hm : 0 ≤ (B:ℝ)*δ := by positivity
  apply abs_sub_le_iff.mpr
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (bias_pos B w i).le) hm)
    exact power_difference B (le_add_of_nonneg_right (norm_nonneg _)) (by positivity)
      (by linarith only [he]) hδ
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (bias_pos B z i).le) hm)
    exact power_difference B (le_add_of_nonneg_right (norm_nonneg _)) (by positivity)
      (by linarith only [he',h i]) hδ

theorem total_change (B : ℕ) (hδ : 0 ≤ δ) (h : ∀ i, ‖z i-w i‖ ≤ δ) :
    (∑ i, |bias B z i - bias B w i|) ≤ B*δ*(totalBias B z + totalBias B w) := by
  simpa only [totalBias,← mul_sum,sum_add_distrib] using
    (sum_le_sum (s:=univ) fun i _ => bias_diff B hδ h i)

#print axioms power_difference
#print axioms bias_diff
#print axioms total_change

end Cyclic.Orders.Joint.Crossing
end
