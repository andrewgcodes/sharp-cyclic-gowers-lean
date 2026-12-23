import SharpDescentFibreDefs
import Mathlib.MeasureTheory.Integral.Average

/-! Choose one auxiliary parameter after averaging all the other inputs.
There is no loss in the lower bound. -/
noncomputable section
namespace Cyclic.Sharp.Fibre
open MeasureTheory
set_option autoImplicit false

variable {X Y Z' I : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z']
    [MeasurableSpace I]
    {μ : Measure X} {ν : Measure Y} {ρ : Measure Z'} {π : Measure I}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    [IsProbabilityMeasure π]

lemma integral_three (f : X × Y × Z' → ℂ) (hf : Integrable f (μ.prod (ν.prod ρ))) :
    (∫ z, f z ∂μ.prod (ν.prod ρ)) = ∫ x, ∫ y, ∫ w, f (x,y,w) ∂ρ ∂ν ∂μ := by
  rw [integral_prod _ hf]
  apply integral_congr_ae
  filter_upwards [hf.prod_right_ae] with x hx
  exact integral_prod _ hx

lemma pick_aux (F : I × X × Y × Z' → ℂ) (hm : Measurable F) (hb : ∀ p, ‖F p‖ ≤ 1)
    {δ : ℝ}
    (h : δ ≤ ‖∫ x, ∫ y, ∫ w, ∫ i, F (i,x,y,w) ∂π ∂ρ ∂ν ∂μ‖) :
    ∃ i, δ ≤ ∫ x, ‖∫ y, ∫ w, F (i,x,y,w) ∂ρ ∂ν‖ ∂μ := by
  let ω := μ.prod (ν.prod ρ)
  have hi : Integrable F (π.prod ω) :=
    Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall hb)
  have hs : (∫ p, ∫ i, F (i,p) ∂π ∂ω) = ∫ i, ∫ p, F (i,p) ∂ω ∂π :=
    (integral_integral_swap (f := fun i p => F (i,p)) hi).symm
  rw [integral_three (fun p => ∫ i, F (i,p) ∂π) hi.integral_prod_right] at hs
  rw [hs] at h
  obtain ⟨i,hle⟩ := exists_integral_le hi.integral_prod_left.norm
  have h₁ := (h.trans (norm_integral_le_integral_norm _)).trans hle
  have hfi : Integrable (fun p => F (i,p)) (μ.prod (ν.prod ρ)) :=
    Integrable.of_bound (hm.comp measurable_prodMk_left).aestronglyMeasurable 1
      (Filter.Eventually.of_forall (fun p => hb (i,p)))
  refine ⟨i,?_⟩
  change δ ≤ ‖∫ p, F (i,p) ∂μ.prod (ν.prod ρ)‖ at h₁
  rw [integral_three _ hfi] at h₁
  exact h₁.trans (norm_integral_le_integral_norm _)

#print axioms pick_aux

end Cyclic.Sharp.Fibre
