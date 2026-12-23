import SharpShortLabels

/-! Averaging the translated tests with Haar measure in the auxiliary
variable. Choose the translate before making the finite selection. -/

noncomputable section
namespace Cyclic.Sharp.Mesh
open MeasureTheory Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {d t k : ℕ}

def score (p : ℕ) [NeZero p] (G : Torus t → CubeArgs k d → ℂ) (u : CubeArgs k d) : ℝ :=
  ∫ z, ‖avg p (G z) u‖ ∂haar t

theorem avg_measurable (p : ℕ) [NeZero p] {G : Torus t → CubeArgs k d → ℂ}
    (hG : Measurable (Function.uncurry G)) :
    Measurable (fun zu : Torus t × CubeArgs k d => avg p (G zu.1) zu.2) := by
  simp only [avg,Fintype.expect_eq_sum_div_card]
  apply Measurable.div_const
  apply Finset.measurable_sum
  intro i _
  exact hG.comp (measurable_fst.prodMk (measurable_snd.add_const _))

lemma avg_bound (p : ℕ) [NeZero p] {G : Torus t → CubeArgs k d → ℂ}
    (hb : ∀ z x, ‖G z x‖ ≤ 1) (z : Torus t) (u : CubeArgs k d) : ‖avg p (G z) u‖ ≤ 1 :=
  (RCLike.norm_expect_le (K := ℂ)).trans (expect_le univ_nonempty fun _ _ => hb z _)

theorem score_le (p : ℕ) [NeZero p] {G : Torus t → CubeArgs k d → ℂ}
    (hb : ∀ z x, ‖G z x‖ ≤ 1) (u : CubeArgs k d) : score p G u ≤ 1 := by
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    (integrable_const (1:ℝ)) (Filter.Eventually.of_forall fun z => avg_bound p hb z u)).trans_eq ?_
  simp

theorem score_mean (p : ℕ) [NeZero p] {G : Torus t → CubeArgs k d → ℂ}
    (hG : Measurable (Function.uncurry G)) (hb : ∀ z x, ‖G z x‖ ≤ 1) :
    Integrable (score p G) (cubeMeasure k d) ∧
    (∫ z, ‖∫ u, G z u ∂cubeMeasure k d‖ ∂haar t) ≤ ∫ u, score p G u ∂cubeMeasure k d := by
  have hi : Integrable (Function.uncurry fun z u => ‖avg p (G z) u‖)
      ((haar t).prod (cubeMeasure k d)) := by
    apply Integrable.of_bound (avg_measurable p hG).norm.aestronglyMeasurable 1
    apply Filter.Eventually.of_forall
    intro z
    change ‖‖avg p (G z.1) z.2‖‖ ≤ (1:ℝ)
    rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
    exact avg_bound p hb _ _
  refine ⟨hi.integral_prod_right,?_⟩
  unfold score
  rw [← integral_integral_swap hi]
  apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    hi.integral_prod_left
  apply Filter.Eventually.of_forall
  intro z
  have hmeas : Measurable (G z) := hG.comp (measurable_const.prodMk measurable_id)
  have hi' : Integrable (G z) (cubeMeasure k d) :=
    Integrable.of_bound hmeas.aestronglyMeasurable 1 (Filter.Eventually.of_forall (hb z))
  dsimp only [Function.uncurry]
  rw [← avg_integral hi' p]
  exact norm_integral_le_integral_norm _

theorem choose_translate {G : Torus t → CubeArgs k d → ℂ} (hG : Measurable (Function.uncurry G))
    (hb : ∀ z x, ‖G z x‖ ≤ 1) {n : ℕ}
    (hh : eps n ≤ ∫ z, ‖∫ u, G z u ∂cubeMeasure k d‖ ∂haar t)
    (p : ℕ) [NeZero p] {D : CubeArgs k d → ℝ} (hi : Integrable D (cubeMeasure k d))
    (hn : ∀ u, 0 ≤ D u) {σ : ℝ} (hσ : 0 < σ)
    (hm : (∫ u, D u ∂cubeMeasure k d) ≤ eps n * σ / 8) :
    ∃ u, eps (n+1) ≤ score p G u ∧ D u ≤ σ / 2 := by
  have hε : 0 < eps n := by unfold eps; positivity
  have he : eps (n+1) = eps n / 2 := by rw [eps, eps,pow_succ,div_div]
  obtain ⟨hs,hu⟩ := score_mean p hG hb
  by_contra! h
  have hw (u) : score p G u ≤ eps (n+1) + (2/σ) * D u := by
    rcases le_or_gt (eps (n+1)) (score p G u) with hu|hl
    · have ht : 1 ≤ 2/σ * D u := by
        rw [div_mul_eq_mul_div,le_div_iff₀ hσ]
        linarith only [h u hu]
      exact (score_le p hb u).trans (ht.trans (le_add_of_nonneg_left (by unfold eps; positivity)))
    · exact hl.le.trans (le_add_of_nonneg_right (mul_nonneg (by positivity) (hn u)))
  have h' := (hh.trans hu).trans (integral_mono hs
    ((integrable_const (eps (n+1))).add (hi.const_mul (2/σ))) hw)
  simp only [Pi.add_apply] at h'
  rw [integral_add (integrable_const _) (hi.const_mul _),integral_const,
    probReal_univ,one_smul,integral_const_mul,he] at h'
  have hg := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 2/σ)
  rw [show 2/σ * (eps n * σ / 8) = eps n / 4 by field_simp; ring] at hg
  linarith only [h',hg,hε]

#print axioms score_mean
#print axioms choose_translate
end Cyclic.Sharp.Mesh
end
