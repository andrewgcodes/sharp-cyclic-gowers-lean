import SharpNetworkEuclidDefs
import SharpPartnersMeasureMap
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! For a noncompact kernel the pushed Haar measure need not be locally
finite or even sigma-finite. Its s-finiteness is enough for the invariant
measure Fubini argument. -/

noncomputable section
namespace Cyclic.Sharp.Euclid
open Finset MeasureTheory Filter
open scoped Classical ENNReal Pointwise BigOperators
set_option autoImplicit false

variable {G : Type} [MeasurableSpace G] {d n : ℕ}

theorem ac_projection [AddCommGroup G] [MeasurableAdd G]
    {ρ μ : Measure G} [SFinite ρ] [ρ.IsAddLeftInvariant]
    (hμ : μ ≪ ρ) (f : G →+ E d) (hf : Measurable f) (hs : Function.Surjective f) :
    μ.map f ≪ volume := by
  let _ : (ρ.map f).IsAddLeftInvariant := isAddLeftInvariant_map f.toAddHom hf hs
  exact (hμ.map hf).trans (absolutelyContinuous_of_isAddLeftInvariant _ _ (NeZero.ne _))

theorem haar_projection [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [BorelSpace G] [SigmaCompactSpace G] {ρ μ : Measure G} [ρ.IsAddHaarMeasure]
    (hμ : μ ≪ ρ) (f : G →+ E d) (hf : Continuous f) (hs : Function.Surjective f) :
    μ.map f ≪ volume :=
  ac_projection hμ f hf.measurable hs

#print axioms ac_projection
#print axioms haar_projection

end Cyclic.Sharp.Euclid
end
