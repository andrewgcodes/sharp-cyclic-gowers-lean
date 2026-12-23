import SharpNetworkSplitExt
import SharpNetworkSplitTopology

/-! Haar measure on the split extension. The only correction to the label
coordinate over the torus equivalence is a translation of counting measure. -/

noncomputable section
namespace Cyclic.Sharp
open Finset MeasureTheory
open scoped Classical Pointwise BigOperators Matrix
set_option autoImplicit false
variable {d m r s : ℕ} {M : Matrix (Fin m) (Fin d) ℤ}

namespace Split
variable (u : Split M)

open Ext

lemma interchange {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (a : Measure X) (b : Measure Y) (c : Measure Z) [SFinite a] [SFinite b] [SFinite c] :
    MeasurePreserving (fun q : (X × Y) × Z => ((q.1.1,q.2),q.1.2))
      ((a.prod b).prod c) ((a.prod c).prod b) := by
  have h : MeasurePreserving (@Prod.swap Y Z) (b.prod c) (c.prod b) :=
    Measure.measurePreserving_swap
  exact ((measurePreserving_prodAssoc a c b).symm _).comp
    (((MeasurePreserving.id a).prod h).comp (measurePreserving_prodAssoc a b c))

theorem ext_haar : MeasurePreserving u.extEquiv (μ M) ((μ u.active).prod (haar (d-M.rank))) := by
  let c := Measure.count (α := Z m)
  let shift := fun x : Torus d => u.active *ᵥ floorTuple (u.realEquiv (rep x)).1
  let f := fun x : Torus d => fun k : Z m => k - shift x
  have hm : Measurable shift :=
    (measurable_matrix u.active).comp ((measurable_floorTuple _).comp
      (u.realEquiv.toLinearMap.continuous_of_finiteDimensional.measurable.comp
        (measurable_rep _)).fst)
  have hf : Measurable (Function.uncurry f) := measurable_snd.sub (hm.comp measurable_fst)
  have hs := u.torus_haar.skew_product hf (μc := c) (μd := c)
    (Filter.Eventually.of_forall (fun x => (measurePreserving_sub_right c (shift x)).map_eq))
  have h₁ := hs.comp (measurePreserving_coords M)
  have h₂ := (interchange (haar M.rank) (haar (d-M.rank)) c).comp h₁
  exact ((measurePreserving_mk u.active).prod (MeasurePreserving.id (haar (d-M.rank)))).comp h₂

theorem ext_haar_symm :
    MeasurePreserving u.extEquiv.symm ((μ u.active).prod (haar (d-M.rank))) (μ M) :=
  MeasurePreserving.symm u.extMeas u.ext_haar

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem integral_ext (F : Ext M → V) (hF : Integrable F (μ M)) :
    (∫ x, F x ∂μ M) = ∫ a, ∫ b, F (u.extEquiv.symm (a,b))
      ∂haar (d-M.rank) ∂μ u.active := by
  have he : MeasurePreserving u.extMeas.symm ((μ u.active).prod (haar (d-M.rank))) (μ M) :=
    u.ext_haar_symm
  refine (he.integral_comp' F).symm.trans ?_
  exact integral_prod _ ((he.integrable_comp_emb u.extMeas.symm.measurableEmbedding).mpr hF)

theorem integral_torus (F : Torus d → V) (hF : Integrable F (haar d)) :
    (∫ x, F x ∂haar d) = ∫ a, ∫ b, F (u.torusEquiv.symm (a,b))
      ∂haar (d-M.rank) ∂haar M.rank := by
  have he : MeasurePreserving u.torusMeas.symm ((haar M.rank).prod (haar (d-M.rank))) (haar d) :=
    u.torus_haar_symm
  refine (he.integral_comp' F).symm.trans ?_
  exact integral_prod _ ((he.integrable_comp_emb u.torusMeas.symm.measurableEmbedding).mpr hF)

#print axioms ext_haar
#print axioms ext_haar_symm
#print axioms integral_ext
#print axioms integral_torus

end Split
end Cyclic.Sharp
end
