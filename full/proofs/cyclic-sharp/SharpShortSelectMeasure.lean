import SharpShortSelectDefs
import SharpShortThickMeasure

/-! Disintegration of two extension variables. Integration over any
measurable choice of lifts is dominated by the full nonnegative integral. -/
noncomputable section
namespace Cyclic.Sharp.Fibre
open MeasureTheory UnitAddTorus Finset
open scoped Classical ENNReal
set_option autoImplicit false
variable {d m t n : ℕ} {M : Mat d m}

theorem qa_preserving (M : Mat d m) :
    MeasurePreserving (Function.uncurry (qa M)) ((steps 2 d).prod Measure.count)
      ((Ext.μ M).prod (Ext.μ M)) := by
  let c := Measure.count (α := Z m)
  have he : Measure.count (α := Z m × Z m) = c.prod c := by
    apply Measure.ext_of_singleton
    rintro ⟨a,b⟩
    rw [← Set.singleton_prod_singleton,Measure.prod_prod]
    simp [c,Set.singleton_prod_singleton]
  rw [he]
  exact ((Ext.measurePreserving_mk M).prod (Ext.measurePreserving_mk M)).comp
    ((Thick.shuffle (haar d) (haar d) c c).comp
      ((measurePreserving_finTwoArrow (haar d)).prod (MeasurePreserving.id (c.prod c))))

lemma qa_section (a : TorusPair d) {q : Ext M × Ext M}
    (h1 : q.1.base = a 0) (h2 : q.2.base = a 1) :
    qa M a (q.1.label,q.2.label) = q := by
  rw [qa,← h1,← h2]
  rfl

lemma qa_fixed (M : Mat d m) (l : Z m × Z m) : Measurable (fun a => qa M a l) :=
  (qa_measurable M).comp (measurable_id.prodMk measurable_const)

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : Ext M × Ext M → E}

theorem qa_fubini (hf : Integrable F ((Ext.μ M).prod (Ext.μ M))) :
    Integrable (fun a => ∑' l, F (qa M a l)) (steps 2 d) ∧
      (∫ q, F q ∂(Ext.μ M).prod (Ext.μ M)) =
        ∫ a, (∑' l, F (qa M a l)) ∂steps 2 d := by
  have hp := qa_preserving M
  have hi := hp.integrable_comp_of_integrable hf
  unfold Function.comp Function.uncurry at hi
  have he : (fun a => ∫ l, F (qa M a l) ∂Measure.count) =ᵐ[steps 2 d]
      (fun a => ∑' l, F (qa M a l)) := by
    filter_upwards [hi.prod_right_ae] with a ha
    rw [integral_countable ha]
    simp [Measure.real_def]
  refine ⟨hi.integral_prod_left.congr he,?_⟩
  rw [Thick.integral_comp hp hf]
  simp only [Function.uncurry]
  rw [integral_prod _ hi]
  exact integral_congr_ae he

theorem qa_integral (hf : Integrable F ((Ext.μ M).prod (Ext.μ M))) :
    (∫ q, F q ∂(Ext.μ M).prod (Ext.μ M)) =
      ∫ a, (∑' l, F (qa M a l)) ∂steps 2 d :=
  (qa_fubini hf).2
end

theorem qa_dominates {F : Ext M × Ext M → ℝ} (hf : Integrable F ((Ext.μ M).prod (Ext.μ M)))
    (hp : ∀ x, 0 ≤ F x) {q : TorusPair d → Ext M × Ext M}
    (h1 : ∀ a, (q a).1.base = a 0) (h2 : ∀ a, (q a).2.base = a 1) :
    ∀ᵐ a ∂steps 2 d, F (q a) ≤ ∑' l, F (qa M a l) := by
  have hi := (qa_preserving M).integrable_comp_of_integrable hf
  filter_upwards [hi.prod_right_ae] with a ha
  have hs : Summable (fun l => F (qa M a l)) :=
    (integrable_count_iff.mp ha).of_nonneg_of_le (fun _ => hp _) (fun _ => le_abs_self _)
  have h := hs.le_tsum ((q a).1.label,(q a).2.label) (fun _ _ => hp _)
  simpa only [qa_section a (h1 a) (h2 a)] using h

theorem qa_integral_lower {F : Ext M × Ext M → ℝ} (hf : Integrable F ((Ext.μ M).prod (Ext.μ M)))
    (hp : ∀ x, 0 ≤ F x) {q : TorusPair d → Ext M × Ext M}
    (h1 : ∀ a, (q a).1.base = a 0) (h2 : ∀ a, (q a).2.base = a 1)
    {g : TorusPair d → ℝ} (hg : Integrable g (steps 2 d)) (hle : ∀ᵐ a ∂steps 2 d, g a ≤ F (q a)) :
    (∫ a, g a ∂steps 2 d) ≤ ∫ x, F x ∂(Ext.μ M).prod (Ext.μ M) := by
  rw [qa_integral hf]
  refine integral_mono_ae hg (qa_fubini hf).1 ?_
  filter_upwards [hle,qa_dominates hf hp h1 h2] with a ha hb using ha.trans hb

theorem qa_set_lower {F : Ext M × Ext M → ℝ} (hf : Integrable F ((Ext.μ M).prod (Ext.μ M)))
    (hp : ∀ x, 0 ≤ F x) {q : TorusPair d → Ext M × Ext M}
    (h1 : ∀ a, (q a).1.base = a 0) (h2 : ∀ a, (q a).2.base = a 1)
    {A : Set (TorusPair d)} (hA : MeasurableSet A) {δ : ℝ} (h : ∀ a ∈ A, δ ≤ F (q a)) :
    δ * (steps 2 d).real A ≤ ∫ x, F x ∂(Ext.μ M).prod (Ext.μ M) := by
  rw [mul_comm,← smul_eq_mul,← integral_indicator_const δ hA]
  refine qa_integral_lower hf hp h1 h2 ((integrable_const δ).indicator hA) ?_
  filter_upwards with a
  by_cases ha : a ∈ A
  · exact (Set.indicator_of_mem ha _).le.trans (h a ha)
  · exact (Set.indicator_of_notMem ha _).le.trans (hp _)

#print axioms qa_preserving
#print axioms qa_fubini
#print axioms qa_set_lower
end Cyclic.Sharp.Fibre
end
