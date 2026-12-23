import SharpShortRestrictionOverlap

/-! Fibre masses, disintegration of Haar overlap and domination by
horizontal autocorrelation on a union of thick fibres. -/

noncomputable section
namespace Cyclic.Sharp.Restriction
open MeasureTheory
open scoped Classical ENNReal
set_option autoImplicit false

variable {Y T : Type} [MeasurableSpace Y] [MeasurableSpace T]

def fibre (ν : Measure T) (B : Set (Y × T)) (y : Y) : ℝ := ν.real {t | (y,t) ∈ B}

variable {μ : Measure Y} {ν : Measure T} {B : Set (Y × T)}

omit [MeasurableSpace Y] in
lemma fibre_nonneg (ν : Measure T) (B : Set (Y × T)) (y : Y) : 0 ≤ fibre ν B y :=
  measureReal_nonneg

omit [MeasurableSpace Y] in
lemma fibre_le_one (ν : Measure T) [IsProbabilityMeasure ν] (B : Set (Y × T)) (y : Y) :
    fibre ν B y ≤ 1 := measureReal_le_one

lemma fibre_measurable (ν : Measure T) [SFinite ν] (hB : MeasurableSet B) :
    Measurable (fibre ν B) := (measurable_measure_prodMk_left (ν := ν) hB).ennreal_toReal

theorem fibre_integral [SFinite μ] [SFinite ν] (hB : MeasurableSet B)
    (hfin : (μ.prod ν) B ≠ ⊤) :
    Integrable (fibre ν B) μ ∧ (∫ y, fibre ν B y ∂μ) = (μ.prod ν).real B := by
  have hi : Integrable (B.indicator (1 : Y × T → ℝ)) (μ.prod ν) :=
    (integrableOn_const hfin).integrable_indicator hB
  have he : fibre ν B = fun y => ∫ t, B.indicator (1 : Y × T → ℝ) (y,t) ∂ν := by
    funext y
    exact (integral_indicator_one (μ := ν) (measurable_prodMk_left (x := y) hB)).symm
  rw [he,← integral_prod _ hi,integral_indicator_one hB]
  exact ⟨hi.integral_prod_left,rfl⟩

variable [AddCommGroup Y] [AddCommGroup T] [MeasurableAdd₂ Y] [MeasurableAdd₂ T]
    [SFinite μ] [IsProbabilityMeasure ν] [ν.IsAddLeftInvariant]

scoped instance measurableAddProd : MeasurableAdd₂ (Y × T) where
  measurable_add := (measurable_fst.fst.add measurable_snd.fst).prodMk
    (measurable_fst.snd.add measurable_snd.snd)

omit [MeasurableAdd₂ Y] [MeasurableSpace Y] in
theorem fibre_overlap_le (B : Set (Y × T)) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (z : Y × T) {y : Y} (hy : fibre ν B y = 0 ∨ ρ ≤ fibre ν B y) :
    ρ * fibre ν {x | x ∈ B ∧ x + z ∈ B} y ≤ fibre ν B y * fibre ν B (y+z.1) := by
  let A := {x | x ∈ B ∧ x+z ∈ B}
  have hl : fibre ν A y ≤ fibre ν B y :=
    measureReal_mono (fun _ h => h.1)
  have hr : fibre ν A y ≤ fibre ν B (y+z.1) := by
    let S := {u : T | (y+z.1,u) ∈ B}
    have hsub : {t | (y,t) ∈ A} ⊆ (fun t => t+z.2) ⁻¹' S := fun _ h => h.2
    have h := measureReal_mono (μ := ν) hsub
    rw [measureReal_def,measureReal_def,measure_preimage_add_right] at h
    exact h
  rcases hy with h | h
  · exact (mul_le_mul_of_nonneg_left hl hρ).trans_eq (by rw [h,mul_zero,zero_mul])
  · exact mul_le_mul h hr (fibre_nonneg _ _ _) (fibre_nonneg _ _ _)

theorem overlap_bound (hB : MeasurableSet B) (hfin : (μ.prod ν) B ≠ ⊤)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hfib : ∀ᵐ y ∂μ, fibre ν B y = 0 ∨ ρ ≤ fibre ν B y)
    (z : Y × T) :
    ρ * overlap (μ.prod ν) B z ≤ corr μ (fibre ν B) z.1 := by
  have h₁ := (fibre_integral hB hfin).1
  have h₂ := fibre_integral (μ := μ) (ν := ν) (overlap_set hB z)
    (measure_ne_top_of_subset (fun _ h => h.1) hfin)
  have h₃ : Integrable (fun y => fibre ν B y * fibre ν B (y+z.1)) μ := by
    apply h₁.mul_bdd (c := 1) ((fibre_measurable ν hB).comp
      (measurable_add_const z.1)).aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun y => by
      rw [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg (fibre_nonneg _ _ _)]; exact fibre_le_one _ _ _)
  rw [overlap,← h₂.2,← integral_const_mul]
  apply integral_mono_ae (h₂.1.const_mul ρ) h₃
  filter_upwards [hfib] with y hy
  exact fibre_overlap_le B hρ z hy

#print axioms fibre_integral
#print axioms overlap_bound
end Cyclic.Sharp.Restriction
end
