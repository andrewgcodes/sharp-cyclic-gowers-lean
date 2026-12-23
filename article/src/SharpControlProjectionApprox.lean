import CoordDecoder
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Bounded Lipschitz approximation on a compact metric space

We approximate the two real components by lower envelopes of cones.
Projection to the closed unit disk keeps the range and does not enlarge
the approximation error. Only existence of a finite seminorm is needed.
-/
noncomputable section
namespace Cyclic.Sharp.Transfer
open MeasureTheory
open scoped NNReal ComplexConjugate
set_option autoImplicit false
variable {X : Type} [MetricSpace X] [CompactSpace X] {ε : ℝ}

lemma real_approx {f : X → ℝ} (hf : Continuous f) (hb : ∀ x, |f x| ≤ 1) (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ g : X → ℝ, (∀ x y, |g x - g y| ≤ K * dist x y) ∧
      ∀ x, |f x - g x| ≤ ε := by
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hf) ε hε
  let K := 2/δ
  have hK : 0 ≤ K := by unfold K;positivity
  let c := fun x y => f y + K * dist x y
  have he (x : X) : ∃ z, ∀ y, c x z ≤ c x y := by
    have hc : Continuous (c x) := hf.add (continuous_const.mul (continuous_const.dist continuous_id))
    obtain ⟨z,_,hz⟩ := isCompact_univ.exists_isMinOn (Set.nonempty_of_mem
      (Set.mem_univ x)) hc.continuousOn
    exact ⟨z,fun y => hz (Set.mem_univ y)⟩
  choose z hz using he
  let g := fun x => c x (z x)
  have h1 (x y : X) : g x - g y ≤ K * dist x y := by
    have h := hz x (z y)
    unfold g c at *
    linarith only [h,mul_le_mul_of_nonneg_left (dist_triangle x y (z y)) hK]
  refine ⟨K,hK,g,fun x y => ?_,fun x => ?_⟩
  · have h := h1 y x
    rw [dist_comm y x] at h
    exact abs_le.mpr ⟨by linarith [h],h1 _ _⟩
  have hu : g x ≤ f x := by
    have hx := hz x x
    simp only [c,dist_self,mul_zero,add_zero] at hx
    exact hx
  rw [abs_of_nonneg (sub_nonneg.mpr hu)]
  have h0 : f x - f (z x) ≤ ε + K * dist x (z x) := by
    rcases lt_or_ge (dist x (z x)) δ with h|h
    · have h' := hd h
      rw [Real.dist_eq] at h'
      exact ((le_abs_self _).trans h'.le).trans
        (le_add_of_nonneg_right (mul_nonneg hK dist_nonneg))
    have h2 : 2 ≤ K * dist x (z x) :=
      (div_mul_cancel₀ 2 hδ.ne').symm.le.trans (mul_le_mul_of_nonneg_left h hK)
    linarith [abs_le.mp (hb x),abs_le.mp (hb (z x))]
  change f x - (f (z x) + K * dist x (z x)) ≤ ε
  linarith

lemma continuous_approx {f : X → ℂ} (hf : Continuous f) (hb : ∀ x, ‖f x‖ ≤ 1)
    (hε : 0 < ε) :
    ∃ (g : X → ℂ) (K : ℝ≥0), LipschitzWith K g ∧ (∀ x, ‖g x‖ ≤ 1) ∧
      ∀ x, ‖f x - g x‖ ≤ ε := by
  obtain ⟨R,hR,r,hr,he⟩ := real_approx (Complex.continuous_re.comp hf)
    (fun x => (Complex.abs_re_le_norm _).trans (hb x)) (half_pos hε)
  obtain ⟨I,hI,i,hi,hj⟩ := real_approx (Complex.continuous_im.comp hf)
    (fun x => (Complex.abs_im_le_norm _).trans (hb x)) (half_pos hε)
  let u := fun x => (⟨r x,i x⟩ : ℂ)
  refine ⟨fun x => Coord.clip (u x),⟨R+I,add_nonneg hR hI⟩,
    LipschitzWith.of_dist_le_mul ?_,fun x => Coord.norm_clip _,fun x => ?_⟩
  · intro x y
    rw [dist_eq_norm_sub]
    apply (Coord.clip_contract _ _).trans
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    change |r x-r y|+|i x-i y| ≤ (R+I)*dist x y
    rw [add_mul]
    exact add_le_add (hr x y) (hi x y)
  have h := Coord.clip_contract (f x) (u x)
  rw [Coord.clip_eq (hb x)] at h
  exact h.trans ((Complex.norm_le_abs_re_add_abs_im _).trans
    ((add_le_add (he x) (hj x)).trans_eq (add_halves _)))

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

lemma bounded_integral_approx {f : X → ℂ} (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1)
    (hε : 0 < ε) :
    ∃ (g : X → ℂ) (K : ℝ≥0), LipschitzWith K g ∧ (∀ x, ‖g x‖ ≤ 1) ∧
      (∫ x, ‖f x - g x‖ ∂μ) ≤ ε := by
  have hi : Integrable f μ :=
    (integrable_const (1:ℝ)).mono' hf.aestronglyMeasurable (Filter.Eventually.of_forall hb)
  obtain ⟨v,hv,hvi⟩ := hi.exists_boundedContinuous_integral_sub_le (half_pos hε)
  have hl : LipschitzWith 1 Coord.clip := LipschitzWith.of_dist_le_mul fun z w => by
    simpa only [dist_eq_norm_sub,NNReal.coe_one,one_mul] using Coord.clip_contract z w
  obtain ⟨g,K,hg,hb',he⟩ := continuous_approx (hl.continuous.comp v.continuous)
    (fun _ => Coord.norm_clip _) (half_pos hε)
  refine ⟨g,K,hg,hb',?_⟩
  have h (x : X) : ‖f x - g x‖ ≤ ‖f x - v x‖ + ε/2 := by
    have he' := Coord.clip_contract (f x) (v x)
    rw [Coord.clip_eq (hb x)] at he'
    exact (norm_sub_le_norm_sub_add_norm_sub _ (Coord.clip (v x)) _).trans
      (add_le_add he' (he x))
  apply le_trans (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    ((hi.sub hvi).norm.add (integrable_const (ε/2))) (Filter.Eventually.of_forall h))
  simp only [Pi.add_apply]
  rw [integral_add (hi.sub hvi).norm (integrable_const _),integral_const]
  simpa using (add_le_add_left hv (ε/2)).trans_eq (add_halves ε)

#print axioms real_approx
#print axioms continuous_approx
#print axioms bounded_integral_approx
end Cyclic.Sharp.Transfer
