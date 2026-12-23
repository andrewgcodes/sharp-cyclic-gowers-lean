import SharpPartnersConcentrationMasks
import SharpPartnersConcentrationRank

noncomputable section
open MeasureTheory Filter Topology Finset
open scoped Classical ENNReal
namespace Cyclic.Sharp.Star
open Euclid (Four Three Coupling omit1 omit2 omit3 omit4)
set_option autoImplicit false
variable {G H X : Type} [AddCommGroup G] [MeasurableSpace G]
  [AddCommGroup H] [MeasurableSpace H] [AddCommGroup X] [MeasurableSpace X]
  {m : Measure G} {τ : Measure H} {ρ : Measure X} [SFinite m] [SFinite τ]
  {T : Param X → ℂ} {f : X → ℂ} {e : G × H ≃+ X} {S : Set G}

variable [MeasurableAdd₂ X] [MeasurableNeg X] [SFinite ρ] [ρ.IsAddLeftInvariant]
  [MeasurableAdd₂ H] [MeasurableNeg H] [τ.IsAddLeftInvariant]
  [MeasurableAdd₂ G] [MeasurableNeg G] [m.IsAddLeftInvariant]

lemma mixed_bound (he : MeasurePreserving e (m.prod τ) ρ) (hT : Reflect.Phase T)
    (hf : Measurable f) (hp : Base ρ (power f)) :
    ‖Reflect.mixed ρ T (Reflect.same f)‖ ≤ ∫ z, bound (fibrePower τ e f) z ∂law m := by
  have hb := conditional_bound he hp hT
  have hg := fibrePower_base he hp
  have hI := conditional_measurable he hf hT
  rw [← conditional_mean he hf hp hT]
  exact (norm_integral_le_integral_norm _).trans
    (integral_mono_ae (signed_integrable hg hI hb).norm (integral_le_one hg hg.bound_ok).1 hb)

/-- Restrict at the active base only, reflect it to all vertices upstairs,
then bound the passive integrals for this restricted function. -/
theorem hereditary (he : MeasurePreserving e (m.prod τ) ρ) (he' : Measurable e.symm)
    (hT : Reflect.Phase T) (hf : Measurable f) (hp : Base ρ (power f)) :
    Hereditary m (fibrePower τ e f) (conditional τ e T f) := by
  intro S hS
  let B := project e ⁻¹' S
  have hB : MeasurableSet B := (measurable_fst.comp he') hS
  have hb : Base ρ (power (B.indicator f)) := by
    rw [power_indicator]
    exact hp.indicator hB
  have h := mixed_bound he hT (hf.indicator hB) hb
  unfold B at h
  rw [fibre_restrict] at h
  have hcs := Reflect.gcs_one hp hT (Reflect.base_mask hB hf) ∅
  rw [show Reflect.atBase f B ∅ = B.indicator f from if_pos rfl] at hcs
  rw [signed_fibre he he' hf hp hT hS]
  apply le_trans _ (hcs.trans h)
  have ha := pow_le_pow_left₀ (abs_nonneg _)
    (Complex.abs_re_le_norm (Reflect.mixed ρ T (Reflect.atBase f B))) 16
  rwa [Even.pow_abs (by decide : Even 16)] at ha

/-- The complete analytic input to rank concentration. -/
theorem conditional_data (he : MeasurePreserving e (m.prod τ) ρ) (he' : Measurable e.symm)
    (hT : Reflect.Phase T) (hf : Measurable f) (hu : ∀ x, ‖f x‖ ≤ 1)
    (ht : Base ρ (square f)) :
    Base m (fibrePower τ e f) ∧ Measurable (conditional τ e T f) ∧
    (∀ᵐ z ∂law m, ‖conditional τ e T f z‖ ≤ bound (fibrePower τ e f) z) ∧
    (∫ z, conditional τ e T f z ∂law m) = Reflect.mixed ρ T (Reflect.same f) ∧
    Hereditary m (fibrePower τ e f) (conditional τ e T f) := by
  have hp := base_power hf hu ht
  exact ⟨fibrePower_base he hp,conditional_measurable he hf hT,conditional_bound he hp hT,
    conditional_mean he hf hp hT,hereditary he he' hT hf hp⟩

#print axioms hereditary
#print axioms conditional_data
#print axioms concentration

end Cyclic.Sharp.Star
end
