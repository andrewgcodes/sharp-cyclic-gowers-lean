import OrdersCrossingFourth

/-! The joint weight on the two phase-space
points contains the magnitude of their auxiliary Gram
coefficient. Its total mass is at most one. -/
noncomputable section
namespace Cyclic.Orders.Joint.Crossing
open Finset Gowers
open NearFour.Exact.Weyl (exchange expand_weighted form gram_square orient orient_norm orient_mul)
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
variable {T X : Type} [Fintype T] [Fintype X]
  {w : T → ℝ} {a : T → ℂ} (K : T → T → ℂ)


lemma weighted_square (w g : T → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hm : (𝔼 i, w i) ≤ 1) (hg : ∀ i, 0 ≤ g i) :
    (𝔼 i, w i * g i)^2 ≤ 𝔼 i, w i * g i^2 := by
  let v := fun i => (Fintype.card T:ℝ)⁻¹ * w i
  have hv (i) : 0 ≤ v i := mul_nonneg (by positivity) (hw i)
  have hs : (∑ i, v i) ≤ 1 := by
    simpa only [Fintype.expect_eq_sum_div_card,div_eq_inv_mul,mul_sum,v] using hm
  have h := weighted_power v g hv hs hg (by decide : 0 < 2)
  simpa only [Fintype.expect_eq_sum_div_card,div_eq_inv_mul,mul_sum,v,mul_assoc] using h

omit [Fintype T] in
lemma gram_le [Nonempty X] (F : T → X → ℂ) (hf : ∀ i x, ‖F i x‖ ≤ 1) (i j : T) :
    ‖gramEntry F i j‖ ≤ 1 := by
  refine (RCLike.norm_expect_le (K:=ℂ)).trans (expect_le univ_nonempty ?_)
  intro x _
  rw [norm_mul,Complex.norm_conj]
  exact mul_le_one₀ (hf i x) (norm_nonneg _) (hf j x)

def jointWeight (w : T → ℝ) (F : T → X → ℂ) (z : T × T) :=
  w z.1*w z.2*‖gramEntry F z.1 z.2‖

lemma joint_total [Nonempty X] (hw : ∀ i, 0 ≤ w i) (hm : (𝔼 i, w i) ≤ 1)
    (F : T → X → ℂ) (hf : ∀ i x, ‖F i x‖ ≤ 1) :
    (𝔼 z, jointWeight w F z) ≤ 1 := by
  rw [← univ_product_univ,expect_product]
  calc
    _ ≤ 𝔼 i, 𝔼 j, w i * w j := by
      refine expect_le_expect fun i _ => expect_le_expect fun j _ => ?_
      exact mul_le_of_le_one_right (mul_nonneg (hw i) (hw j)) (gram_le F hf i j)
    _ = (𝔼 i, w i)*(𝔼 j, w j) := by simp only [← mul_expect,← expect_mul]
    _ ≤ 1 := mul_le_one₀ hm (expect_nonneg fun i _ => hw i) hm

#print axioms weighted_square
#print axioms gram_le
#print axioms joint_total

end Cyclic.Orders.Joint.Crossing
end
