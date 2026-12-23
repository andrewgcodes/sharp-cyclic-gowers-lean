import OrdersControlNearFourEmbedding

/-! Transfer the decoder to the ambient sparse quotient. Small
displacements lift quantitatively. Larger distances use the unit bound. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open Nil
open scoped Classical BigOperators
set_option autoImplicit false

namespace Clock
open Period

lemma transfer_estimate {d e : ℕ} {G : Model d} {J : Model e} (φ : G.Hom J)
    {L K M : ℝ} (hl : 1 ≤ L) (hk : J.StepBound K) (hm : 1 ≤ M)
    (hinv : ∀ x y z, ‖z‖ ≤ L⁻¹ → J.EquivMod (J.mul z (φ.toFun x)) (φ.toFun y) →
      G.dist x y ≤ L * ‖z‖) {F : Vec d → ℂ} (hf : G.Decoder 1 M F) (x y) :
    ‖F x - F y‖ ≤ 2 * (M * (L * K)) * J.dist (φ.toFun x) (φ.toFun y) := by
  let r := J.dist (φ.toFun x) (φ.toFun y)
  have hr : 0 ≤ r := J.dist_nonneg _ _
  have hp : 0 < L := by linarith
  have hm' : 0 ≤ M := by linarith
  have hk' := hk.one
  have he : 2 * (M * (L * K)) * r = 2 * (M * (L * (K*r))) := by ring
  change ‖F x - F y‖ ≤ _ * r
  rw [he]
  have h₀ : 0 ≤ K*r := by positivity
  by_cases h : L * (K*r) < 1
  · have hs := (le_mul_of_one_le_left h₀ hl).trans_lt h
    obtain ⟨z,hz,hz'⟩ := hk.displacement (x := φ.toFun x) (y := φ.toFun y) hs
    have hsmall : ‖z‖ ≤ L⁻¹ := by
      rw [← one_div,le_div_iff₀ hp,mul_comm]
      exact (mul_le_mul_of_nonneg_left hz' hp.le).trans h.le
    refine (hf.2 x y).trans ?_
    have hdist := (hinv _ _ _ hsmall hz).trans (mul_le_mul_of_nonneg_left hz' hp.le)
    exact (mul_le_mul_of_nonneg_left hdist hm').trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))
  have h' := one_le_mul_of_one_le_of_one_le hm (le_of_not_gt h)
  exact (norm_sub_le_of_le (hf.1 x) (hf.1 y)).trans (by linarith)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Pattern ι} {m : ℕ} [NeZero m]
    {B : ℝ} {a : ℕ}

theorem Budget.extend (h : Budget P m B) (hp : ∃ i, P.wt i < 3) {F}
    (hF : (Source P m).Decoder 1 (B^a) F) :
    ∃ F', (Target P m).Decoder 1 (B^(1+(a+(loss+5)))) F' ∧
      ∀ x, F' ((hom P m).toFun x) = F x := by
  have hB := h.four
  have h₁ : 1 ≤ B := by linarith
  have hk : (Target P m).StepBound (B^5) := h.target.chart.stepBound
  have he := transfer_estimate (hom P m) (one_le_pow₀ h₁) hk
    (one_le_pow₀ h₁) (h.inverse hp) hF
  obtain ⟨F',hF',hf⟩ := (Target P m).extend_decoder (hom P m).toFun F
    (L := 2 * (B^a * (B^loss * B^5))) (by positivity) hF.1 he
  refine ⟨F',Quant.weaken hF' ?_,hf⟩
  rw [pow_add B 1,pow_one,pow_add B a,pow_add B loss,← mul_assoc]
  have hs : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

#print axioms Budget.extend
end Clock
end Cyclic.Orders.NearFour
end
