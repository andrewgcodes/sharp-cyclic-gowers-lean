import SharpGowersSignal

/-! The masked factor is bounded above using the positive envelope.
The unmasked factor keeps its phase-sensitive L² norm. -/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal ComplexConjugate Matrix
namespace Cyclic.Sharp.Signal
set_option autoImplicit false

variable {E : Type} [MeasurableSpace E] [AddCommGroup E] [MeasurableAdd₂ E]

variable {m : Measure E} {F : E → ℂ} {J : Integrand E} {B : Set E}

def rms (m : Measure E) (J : Integrand E) (z : E) :=
  Real.sqrt (∫ q, ‖S m J z q‖^2 ∂m.prod m)

omit [MeasurableAdd₂ E] [AddCommGroup E] in
lemma rms_sq (m : Measure E) (J : Integrand E) (z : E) :
    rms m J z ^ 2 = ∫ q, ‖S m J z q‖^2 ∂m.prod m :=
  Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

namespace Frame
variable (h : Frame m F J)
include h
variable [SFinite m] [m.IsAddLeftInvariant]

omit [m.IsAddLeftInvariant] [MeasurableAdd₂ E] in
theorem rms_meas : Measurable (rms m J) :=
  (h.meas_S.norm.pow_const 2).stronglyMeasurable.integral_prod_right.measurable.sqrt

theorem rms_int : Integrable (fun z => rms m J z^2) m := by
  simp only [rms_sq]
  exact h.S_int.integral_prod_left

theorem S_int_at (z : E) : Integrable (fun q => ‖S m J z q‖^2) (m.prod m) := by
  refine (h.dominated.S_sq_int z).mono'
    (h.meas_S.of_uncurry_left.norm.pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun q => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (h.bound_S _ _) _

theorem SB_int_at (hB : MeasurableSet B) (z : E) :
    Integrable (fun q => ‖SB m J B z q‖^2) (m.prod m) := by
  refine (h.dominated.SB_sq_int hB z).mono'
    ((h.meas_SB hB).of_uncurry_left.norm.pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun q => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (h.bound_SB hB _ _) _

theorem S_slice (z : E) :
    (∫ q, ‖S m J z q‖^2 ∂m.prod m) ≤ 1 := by
  apply le_trans _ ((h.dominated.S_slice z).trans (h.dominated.kernel_power z))
  exact integral_mono (h.S_int_at z) (h.dominated.S_sq_int z) fun q =>
    pow_le_pow_left₀ (norm_nonneg _) (h.bound_S _ _) _

theorem S_total :
    (∫ z, rms m J z^2 ∂m) ≤ 1 := by
  simp only [rms_sq]
  rw [← integral_prod _ h.S_int]
  apply le_trans _ h.dominated.S_total.2
  exact integral_mono h.S_int h.dominated.S_total.1 fun q =>
    pow_le_pow_left₀ (norm_nonneg _) (h.bound_S _ _) _

theorem SB_slice (hB : MeasurableSet B) (hf : m B ≠ ⊤) (z : E) :
    (∫ q, ‖SB m J B z q‖^2 ∂m.prod m) ≤ Restriction.overlap m B z ^ 2 := by
  apply le_trans _ (h.dominated.SB_slice hB hf z)
  exact integral_mono (h.SB_int_at hB z) (h.dominated.SB_sq_int hB z) fun q =>
    pow_le_pow_left₀ (norm_nonneg _) (h.bound_SB hB _ _) _

theorem comparison (hB : MeasurableSet B) :
    ‖pairing m J B‖ ≤ ∫ z, Overlap.sb m (envelope F) B z * rms m J z ∂m := by
  have h1 := (memLp_two_iff_integrable_sq (h.dominated.sb_measurable hB).aestronglyMeasurable).mpr
    (h.dominated.sb_total hB).1
  have h2 := (memLp_two_iff_integrable_sq h.rms_meas.aestronglyMeasurable).mpr h.rms_int
  apply le_trans (norm_integral_le_integral_norm _)
  refine integral_mono (h.pair_integrable hB).integral_prod_left.norm
    (h1.integrable_mul h2) fun z => ?_
  apply le_trans (norm_integral_le_integral_norm _)
  simp only [norm_mul,Complex.norm_conj]
  apply le_trans _ (Overlap.cs (h.dominated.SB_measurable hB).of_uncurry_left.norm
    h.meas_S.of_uncurry_left.norm (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    (h.dominated.SB_sq_int hB z) (h.S_int_at z))
  have hm := (memLp_two_iff_integrable_sq (h.dominated.SB_measurable hB).of_uncurry_left.norm.aestronglyMeasurable).mpr
    (h.dominated.SB_sq_int hB z)
  have hn := (memLp_two_iff_integrable_sq h.meas_S.of_uncurry_left.norm.aestronglyMeasurable).mpr
    (h.S_int_at z)
  exact integral_mono_of_nonneg (Eventually.of_forall fun _ => by positivity)
    (hm.integrable_mul hn) (Eventually.of_forall fun q =>
      mul_le_mul_of_nonneg_right (h.bound_SB hB z q) (norm_nonneg _))

theorem swap {T : Type} [MeasurableSpace T] {ν : Measure T} [IsProbabilityMeasure ν]
    {τ : T → E} (ht : Measurable τ) :
    Integrable (Function.uncurry fun t q => ‖S m J (τ t) q‖^2) (ν.prod (m.prod m)) ∧
    (∫ t, rms m J (τ t)^2 ∂ν) = ∫ q, ∫ t, ‖S m J (τ t) q‖^2 ∂ν ∂m.prod m := by
  let g := fun t q => ‖S m J (τ t) q‖^2
  have hm : Measurable (Function.uncurry g) := by
    have he : Measurable (fun p : T × E × E => (τ p.1,p.2)) :=
      (ht.comp measurable_fst).prodMk measurable_snd
    exact (h.meas_S.comp he).norm.pow_const (2:ℕ)
  have hi : Integrable (fun t => rms m J (τ t)^2) ν := by
    have he : Measurable (fun t => rms m J (τ t)^2) := (h.rms_meas.comp ht).pow_const _
    refine Integrable.of_bound he.aestronglyMeasurable 1 (Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _),rms_sq]
    exact h.S_slice _
  have ht' : Integrable (Function.uncurry g) (ν.prod (m.prod m)) := by
    rw [integrable_prod_iff hm.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun t => h.S_int_at (τ t),?_⟩
    simp only [g,Function.uncurry,Real.norm_of_nonneg (sq_nonneg _)]
    simpa only [rms_sq] using hi
  simp only [rms_sq]
  exact ⟨ht',integral_integral_swap (f := g) ht'⟩

end Frame
#print axioms Frame.S_total
#print axioms Frame.SB_slice
#print axioms Frame.comparison
#print axioms Frame.swap
end Cyclic.Sharp.Signal
