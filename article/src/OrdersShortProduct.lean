import OrdersShortSamples

/-! Scoped product instances for the finite-factor specialization of
the abstract toral induction. -/
noncomputable section
namespace Cyclic.Orders.Toral.FiniteFactor
open MeasureTheory Finset Sharp
open scoped Classical ENNReal BigOperators
set_option autoImplicit false

variable {X B : Type} [AddCommGroup X] [MeasurableSpace X] [AddCommGroup B]
  [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]

scoped instance productAdd [MeasurableAdd₂ X] : MeasurableAdd₂ (X × B) where
  measurable_add := (measurable_fst.fst.add measurable_snd.fst).prodMk
    (measurable_fst.snd.add measurable_snd.snd)

scoped instance productNeg [MeasurableNeg X] : MeasurableNeg (X × B) where
  measurable_neg := measurable_fst.neg.prodMk measurable_snd.neg

scoped instance productInvariant (d : ℕ) (ν : Measure B) [IsProbabilityMeasure ν]
    [ν.IsAddLeftInvariant] : ((haar d).prod ν).IsAddLeftInvariant where
  map_add_left_eq_self x := ((measurePreserving_add_left (haar d) x.1).prod
    (measurePreserving_add_left ν x.2)).map_eq

#print axioms productInvariant
#print axioms samples_product
end Cyclic.Orders.Toral.FiniteFactor
end
