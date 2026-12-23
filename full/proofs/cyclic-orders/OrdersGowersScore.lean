import OrdersGowersSplit
import OrdersCoordTorus

/-! An extra derivative over the full base measures the sum of squared
partial Fourier masses. This does not require the family test property. -/
noncomputable section
namespace Cyclic.Orders.Toral
open MeasureTheory Sharp
open scoped Classical ComplexConjugate BigOperators ENNReal
set_option autoImplicit false
variable {X : Type} [AddCommGroup X] [MeasurableSpace X] {J t : ℕ}
variable {f g : X → ℂ} {F : Args J X → X → ℂ}


variable [MeasurableAdd₂ X] (m : Measure X) [IsProbabilityMeasure m] {i : Torus t →+ X}

lemma score_integrable (hi : Measurable i) (hf : Measurable (Function.uncurry F))
    (hb : ∀ a x, ‖F a x‖ ≤ 1) : Integrable (fun a => energy m i (F a)) (law m J) := by
  apply Integrable.of_bound (measurable_energy m i hi hf).aestronglyMeasurable 1
  refine Filter.Eventually.of_forall fun a => ?_
  rw [Real.norm_of_nonneg (energy_nonneg _ _ _)]
  exact energy_bound m i (hb a)

theorem score_more [m.IsAddLeftInvariant] (hi : Measurable i)
    (hf : Measurable (Function.uncurry F)) (hb : ∀ a x, ‖F a x‖ ≤ 1) :
    score m i (more F) = squares m i F := by
  rw [score,integral_cons m (score_integrable m hi (more_measurable hf) (more_unit hb)),squares]
  refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
  simp only [more_cons]
  exact square_identity m i hi hf.of_uncurry_left (hb a)

#print axioms score_more

end Cyclic.Orders.Toral
end
