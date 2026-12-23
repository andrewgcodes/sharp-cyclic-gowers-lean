import SharpShortMixedDefs
import SharpShortTensor
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-! Translated rectangular grids are nets in the full cube parameter
space. Translation of the finite average by a grid point is exact. -/
noncomputable section
namespace Cyclic.Sharp.Mesh
open Finset MeasureTheory
open scoped Classical BigOperators
set_option autoImplicit false

variable {k d p : ℕ} [NeZero p]

scoped instance argsBorel (k d : ℕ) : BorelSpace (CubeArgs k d) := Prod.borelSpace

lemma circle_net (p : ℕ) [NeZero p] (x : UnitAddCircle) :
    ∃ i : ZMod p, dist x (ZMod.toAddCircle i) ≤ 1 / (p:ℝ) := by
  induction x using QuotientAddGroup.induction_on with
  | _ x =>
    have hp : 0 < (p:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
    have h₁ : (1:ℝ) ≤ p := Nat.one_le_cast.mpr (NeZero.pos p)
    let a := round (x*p)
    have h : |x-(a:ℝ)/p| ≤ (1/2)/(p:ℝ) := by
      rw [← mul_div_cancel_right₀ x hp.ne', ← sub_div, abs_div, abs_of_pos hp]
      exact div_le_div_of_nonneg_right (abs_sub_round _) hp.le
    have hh : |x-(a:ℝ)/p| ≤ |(1:ℝ)|/2 :=
      h.trans ((div_le_self (by norm_num) h₁).trans_eq (by rw [abs_one]))
    refine ⟨(a:ZMod p),?_⟩
    rw [ZMod.toAddCircle_intCast,dist_eq_norm_sub, ← AddCircle.coe_sub,
      (AddCircle.norm_coe_eq_abs_iff _ one_ne_zero).mpr hh]
    exact h.trans (div_le_div_of_nonneg_right (by norm_num) hp.le)

lemma torus_net (p : ℕ) [NeZero p] (x : Torus d) :
    ∃ y : Grid p d, dist x (embed p d y) ≤ 1/(p:ℝ) := by
  choose y hy using fun i => circle_net p (x i)
  exact ⟨y,(dist_pi_le_iff (by positivity)).mpr hy⟩

lemma net (p : ℕ) [NeZero p] (x : CubeArgs k d) :
    ∃ y : GridArgs p k d, dist x (embedArgs p k d y) ≤ 1/(p:ℝ) := by
  choose h hh using fun i => torus_net p (x.1 i)
  obtain ⟨y,hy⟩ := torus_net p x.2
  refine ⟨(h,y),?_⟩
  rw [Prod.dist_eq]
  exact max_le ((dist_pi_le_iff (by positivity)).mpr hh) hy

def avg (p : ℕ) [NeZero p] {K : Type} [RCLike K] (f : CubeArgs k d → K)
    (x : CubeArgs k d) : K := 𝔼 u, f (x + embedArgs p k d u)

lemma avg_integrable {K : Type} [RCLike K] {f : CubeArgs k d → K}
    (hf : Integrable f (cubeMeasure k d)) (p : ℕ) [NeZero p] :
    Integrable (avg p f) (cubeMeasure k d) := by
  change Integrable (fun x => avg p f x) (cubeMeasure k d)
  simp only [avg,Fintype.expect_eq_sum_div_card]
  exact (integrable_finsetSum _ (fun u _ => hf.comp_add_right (embedArgs p k d u))).div_const _

lemma avg_integral {K : Type} [RCLike K] {f : CubeArgs k d → K}
    (hf : Integrable f (cubeMeasure k d)) (p : ℕ) [NeZero p] :
    (∫ x, avg p f x ∂cubeMeasure k d) = ∫ x, f x ∂cubeMeasure k d := by
  simp only [avg,Fintype.expect_eq_sum_div_card]
  rw [integral_div,integral_finsetSum _ (fun u _ => hf.comp_add_right (embedArgs p k d u))]
  simp only [integral_add_right_eq_self,← Fintype.expect_eq_sum_div_card,Fintype.expect_const]

lemma avg_sub (p : ℕ) [NeZero p] (f g : CubeArgs k d → ℝ) (x : CubeArgs k d) :
    avg p (fun z => f z - g z) x = avg p f x - avg p g x := by
  simp only [avg,expect_sub_distrib]

lemma avg_shift (f : CubeArgs k d → ℝ) (x : CubeArgs k d) (a : GridArgs p k d) :
    avg p f (x + embedArgs p k d a) = avg p f x := by
  apply Fintype.expect_equiv (Equiv.addLeft a)
  intro v
  rw [Equiv.coe_addLeft,map_add,add_assoc]

lemma oscillation {f : CubeArgs k d → ℝ} (hf : Continuous f) {η : ℝ} (he : 0 < η) :
    ∃ N : ℕ, ∀ (p : ℕ) [NeZero p], N ≤ p →
      ∀ x y, |avg p f x - avg p f y| ≤ η := by
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hf) η he
  obtain ⟨N,hN⟩ := exists_nat_gt (1/δ)
  refine ⟨N,?_⟩
  intro p _ hp x y
  have hsmall : 1/(p:ℝ) < δ := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr (NeZero.pos p)),mul_comm]
    exact (div_lt_iff₀ hδ).mp (hN.trans_le (Nat.cast_le.mpr hp))
  obtain ⟨a,ha⟩ := net p (x-y)
  have hclose : dist x (y + embedArgs p k d a) < δ := by
    rw [← dist_sub_right _ _ y,add_sub_cancel_left]
    exact ha.trans_lt hsmall
  rw [← avg_shift f y a,avg,avg,← expect_sub_distrib]
  apply (Finset.abs_expect_le _ _).trans
  apply Finset.expect_le univ_nonempty
  intro u _
  have ht := h (show dist (x+embedArgs p k d u) ((y+embedArgs p k d a)+embedArgs p k d u) < δ by
    rwa [dist_add_right])
  exact (Real.dist_eq _ _).symm.le.trans ht.le

#print axioms net
#print axioms avg_integral
#print axioms oscillation
end Cyclic.Sharp.Mesh
end
