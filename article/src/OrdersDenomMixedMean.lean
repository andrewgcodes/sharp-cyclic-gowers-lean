import OrdersDenomMixedCube
import Mathlib.Analysis.Convex.Integral

/-! Apply the graph estimate at fixed torus parameter,
then take a moment depending only on the number of directions and use character orthogonality. -/
noncomputable section
namespace Cyclic.Orders.Mixed
open Sharp
open MeasureTheory UnitAddTorus Finset
open scoped BigOperators Classical ComplexConjugate
set_option autoImplicit false

def loss (J : ℕ) : ℕ := 2^(2^J) * 2^(J+1)

variable (J : ℕ)
variable {H : Type} [AddCommGroup H] [Fintype H] {t n : ℕ}
variable (E : Gowers.Args J H → Prop) (γ : Gowers.Args J H → Z t)
    (ψ : Gowers.Args J H → ℂ) (F : Torus t → Gowers.Slots J → H → ℂ)

omit [Fintype H] [AddCommGroup H] in
lemma mixedR_unit (hψ : ∀ a, ‖ψ a‖ ≤ 1) (z : Torus t) :
    Gowers.Bdd (mixedR J E γ ψ z) := by
  intro a
  unfold mixedR
  split
  · rw [norm_mul,Complex.norm_conj]
    exact mul_le_one₀ (hψ a) (norm_nonneg _)
      (((mFourier _).norm_coe_le_norm _).trans_eq mFourier_norm)
  · simp

lemma moment_eq (z : Torus t) : Gowers.U (J+1) (mixedR J E γ ψ z)^(2^(J+1)) =
    𝔼 u : Params (J+1) (Gowers.Args J H), (summand E γ ψ u z).re := by
  have he : mixedR J E γ ψ z = fun x => ψ x * gate (E x) (γ x) z := by
    funext x
    by_cases h : E x <;> simp [mixedR,gate,h]
  simp only [power (Nat.succ_pos J),he,corner_mul,gate_corner,summand]

lemma moment_integrable :
    Integrable (fun z => Gowers.U (J+1) (mixedR J E γ ψ z)^(2^(J+1))) (haar t) := by
  simp only [moment_eq,Fintype.expect_eq_sum_div_card]
  refine (integrable_finsetSum _ fun i _ => ?_).div_const _
  exact ((summand_continuous E γ ψ i).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)).re

theorem moment_bound (hψ : ∀ a, ‖ψ a‖ ≤ 1) :
    (∫ z, Gowers.U (J+1) (mixedR J E γ ψ z)^(2^(J+1)) ∂haar t) ≤ Cube.pr (exactCube (d:=J+1) E (rat ∘ γ)) := by
  simp only [moment_eq,Gowers.pr_expect,Fintype.expect_eq_sum_div_card]
  rw [integral_div,integral_finsetSum]
  · exact div_le_div_of_nonneg_right
      (sum_le_sum (fun i _ => summand_bound E γ hψ i)) (by positivity)
  · intro i _
    exact ((summand_continuous E γ ψ i).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).re

def score (z : Torus t) := ‖Gowers.form (mixedR J E γ ψ z) (F z)‖

lemma score_bound (hψ : ∀ a, ‖ψ a‖ ≤ 1) (hF : ∀ z w x, ‖F z w x‖ ≤ 1)
    (z : Torus t) : score J E γ ψ F z ≤ 1 := by
  unfold score Gowers.form
  apply le_trans (RCLike.norm_expect_le (K := ℂ))
  refine expect_le univ_nonempty (fun a _ => ?_)
  apply le_trans (RCLike.norm_expect_le (K := ℂ))
  refine expect_le univ_nonempty (fun x _ => ?_)
  rw [norm_mul,norm_prod]
  exact mul_le_one₀ (mixedR_unit J E γ ψ hψ z a) (prod_nonneg (fun _ _ => norm_nonneg _))
    (prod_le_one (fun _ _ => norm_nonneg _) (fun w _ => hF z w _))

lemma score_meas (hm : ∀ w x, Measurable fun z => F z w x) :
    Measurable (score J E γ ψ F) := by
  have he (a : Gowers.Args J H) : Measurable (fun z => mixedR J E γ ψ z a) := by
    unfold mixedR
    split
    · exact measurable_const.mul (Complex.continuous_conj.measurable.comp
        (mFourier (γ a)).continuous.measurable)
    · exact measurable_const
  unfold score Gowers.form
  simp only [Fintype.expect_eq_sum_div_card]
  apply Measurable.norm
  apply Measurable.div_const
  apply Finset.measurable_sum
  intro a _
  apply Measurable.div_const
  apply Finset.measurable_sum
  intro x _
  exact (he a).mul (Finset.measurable_prod _ (fun w _ => hm w _))

lemma score_integrable (hψ : ∀ a, ‖ψ a‖ ≤ 1) (hF : ∀ z w x, ‖F z w x‖ ≤ 1)
    (hm : ∀ w x, Measurable fun z => F z w x) (k : ℕ) :
    Integrable (fun z => score J E γ ψ F z ^ k) (haar t) := by
  apply Integrable.of_bound ((score_meas J E γ ψ F hm).pow_const k).aestronglyMeasurable 1
  apply Filter.Eventually.of_forall
  intro z
  rw [norm_pow,Real.norm_of_nonneg (show 0 ≤ score J E γ ψ F z from norm_nonneg _)]
  exact pow_le_one₀ (norm_nonneg _) (score_bound J E γ ψ F hψ hF z)

theorem exact_cubes (hψ : ∀ a, ‖ψ a‖ ≤ 1) (hF : ∀ z w x, ‖F z w x‖ ≤ 1)
    (hm : ∀ w x, Measurable fun z => F z w x)
    (h : eps n ≤ ∫ z, score J E γ ψ F z ∂haar t) :
    eps ((loss J)*n) ≤ Cube.pr (exactCube (d:=J+1) E (rat ∘ γ)) := by
  have hi : Integrable (score J E γ ψ F) (haar t) := by
    simpa only [pow_one] using score_integrable J E γ ψ F hψ hF hm 1
  have ht := score_integrable J E γ ψ F hψ hF hm (loss J)
  have hj : (∫ z, score J E γ ψ F z ∂haar t)^(loss J) ≤ ∫ z, score J E γ ψ F z ^ (loss J) ∂haar t :=
    (convexOn_pow (𝕜 := ℝ) (loss J)).map_integral_le (continuous_id.pow (loss J)).continuousOn
      isClosed_Ici (Filter.Eventually.of_forall (fun z => norm_nonneg _)) hi ht
  have he : eps ((loss J)*n) = (eps n)^(loss J) := by
    rw [eps,eps,div_pow,one_pow,← pow_mul,Nat.mul_comm (loss J) n]
  rw [he]
  refine ((pow_le_pow_left₀ (by unfold eps; positivity) h (loss J)).trans hj).trans ?_
  apply le_trans _ (moment_bound J E γ ψ hψ)
  apply integral_mono ht (moment_integrable J E γ ψ)
  intro z
  have hg : ‖Gowers.form (mixedR J E γ ψ z) (F z)‖^(2^(2^J)) ≤ Gowers.U (J+1) (mixedR J E γ ψ z) :=
    Gowers.graph_bound (mixedR_unit J E γ ψ hψ z) (hF z)
  change score J E γ ψ F z ^ (loss J) ≤ _
  rw [loss,pow_mul]
  exact pow_le_pow_left₀ (by positivity) hg (2^(J+1))

#print axioms moment_bound
#print axioms exact_cubes

end Cyclic.Orders.Mixed
end
