import SharpShortMesh

/-! Translated-grid concentration for arbitrary integrable functions.
Uniform continuity gives the continuous case and Haar invariance makes
the averaging operator an L¹ contraction. -/

noncomputable section
namespace Cyclic.Sharp.Mesh
open MeasureTheory Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {k d : ℕ} {η : ℝ}

lemma continuous_close {f : CubeArgs k d → ℝ} (hf : Continuous f)
    (hi : Integrable f (cubeMeasure k d)) (he : 0 < η) :
    ∃ N : ℕ, ∀ (p : ℕ) [NeZero p], N ≤ p →
      ∀ x, |avg p f x - ∫ y, f y ∂cubeMeasure k d| ≤ η := by
  obtain ⟨N,hN⟩ := oscillation hf he
  refine ⟨N,?_⟩
  intro p _ hp x
  have h : |∫ y, avg p f x - avg p f y ∂cubeMeasure k d| ≤ η := by
    refine abs_integral_le_integral_abs.trans ?_
    refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
      (integrable_const η) (Filter.Eventually.of_forall (hN p hp x))).trans_eq ?_
    simp
  rw [integral_sub (integrable_const _) (avg_integrable hi _),avg_integral hi] at h
  simpa only [integral_const, probReal_univ, one_smul] using h

lemma avg_abs_integral {f : CubeArgs k d → ℝ} (hf : Integrable f (cubeMeasure k d))
    (p : ℕ) [NeZero p] :
    (∫ x, |avg p f x| ∂cubeMeasure k d) ≤ ∫ x, |f x| ∂cubeMeasure k d := by
  refine (integral_mono ((avg_integrable hf p).abs) (avg_integrable hf.abs p) ?_).trans_eq
    (avg_integral hf.abs p)
  intro x
  exact Finset.abs_expect_le _ _

lemma avg_error_integrable {f : CubeArgs k d → ℝ} (hf : Integrable f (cubeMeasure k d))
    (p : ℕ) [NeZero p] :
    Integrable (fun x => |avg p f x - ∫ y, f y ∂cubeMeasure k d|) (cubeMeasure k d) :=
  ((avg_integrable hf p).sub (integrable_const _)).abs

theorem concentration {f : CubeArgs k d → ℝ} (hf : Integrable f (cubeMeasure k d))
    (he : 0 < η) :
    ∃ N : ℕ, ∀ (p : ℕ) [NeZero p], N ≤ p →
      (∫ x, |avg p f x - ∫ y, f y ∂cubeMeasure k d| ∂cubeMeasure k d) ≤ η := by
  obtain ⟨g,hg,hgi⟩ := hf.exists_boundedContinuous_integral_sub_le (show 0 < η/3 by positivity)
  obtain ⟨N,hN⟩ := continuous_close g.continuous hgi (show 0 < η/3 by positivity)
  refine ⟨N,?_⟩
  intro p _ hp
  let μ := cubeMeasure k d
  let r := fun y => f y - g y
  have hi : Integrable r μ := hf.sub hgi
  have hv : (∫ y, |r y| ∂μ) ≤ η/3 := by simpa only [Real.norm_eq_abs] using hg
  have hu := (avg_abs_integral hi p).trans hv
  have ht : |(∫ y, f y ∂μ) - ∫ y, g y ∂μ| ≤ η/3 := by
    rw [← integral_sub hf hgi]
    exact abs_integral_le_integral_abs.trans hv
  have hh (x) : |avg p f x - ∫ y, f y ∂μ| ≤ |avg p r x| + (η/3 + η/3) := by
    have h₁ := hN p hp x
    change |avg p g x - ∫ y, g y ∂μ| ≤ _ at h₁
    unfold r
    rw [avg_sub]
    apply (abs_sub_le _ (avg p g x) _).trans
    apply add_le_add le_rfl
    apply (abs_sub_le _ (∫ y, g y ∂μ) _).trans
    rw [abs_sub_comm (∫ y, g y ∂μ)]
    exact add_le_add h₁ ht
  have hj := (avg_integrable hi p).abs
  refine (integral_mono (avg_error_integrable hf p)
    (hj.add (integrable_const (η/3+η/3))) hh).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add hj (integrable_const _),integral_const,probReal_univ,one_smul]
  linarith only [hu]

#print axioms continuous_close
#print axioms concentration
end Cyclic.Sharp.Mesh
end
