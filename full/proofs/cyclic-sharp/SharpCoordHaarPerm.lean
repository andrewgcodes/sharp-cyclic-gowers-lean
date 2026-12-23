import SharpCoordExt
import SharpCoordHaar
import SharpDescentMaskDefs
import SharpDenomVerticalDefs

/-! Three independent blocks obtained by reindexing product Haar measures. -/
noncomputable section
namespace Cyclic.Sharp.Vertical
open MeasureTheory Coord Finset
set_option autoImplicit false

variable {α β γ δ : Type}

namespace Cells

abbrev prodHaar (α : Type) [Fintype α] : Measure (α → UnitAddCircle) :=
  Measure.pi (fun _ : α => AddCircle.haarAddCircle (T := 1))

lemma reindex [Fintype α] [Fintype β] (e : β ≃ α) :
    MeasurePreserving (fun x : α → UnitAddCircle => fun i => x (e i))
      (prodHaar α) (prodHaar β) :=
  measurePreserving_arrowCongr' (fun _ => AddCircle.haarAddCircle) (fun _ => AddCircle.haarAddCircle)
    e.symm (MeasurableEquiv.refl _) (fun _ => MeasurePreserving.id _)

lemma split2 (α β : Type) [Fintype α] [Fintype β] :
    MeasurePreserving (fun x : α ⊕ β → UnitAddCircle =>
      ((fun i => x (.inl i)),fun j => x (.inr j)))
      (prodHaar (α ⊕ β)) ((prodHaar α).prod (prodHaar β)) :=
  measurePreserving_sumPiEquivProdPi (fun _ => AddCircle.haarAddCircle)

lemma split3 [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] (e : (α ⊕ β ⊕ γ) ≃ δ) :
    MeasurePreserving (fun x : δ → UnitAddCircle =>
      ((fun i => x (e (.inl i))), (fun i => x (e (.inr (.inl i)))),
        fun i => x (e (.inr (.inr i)))))
      (prodHaar δ) ((prodHaar α).prod ((prodHaar β).prod (prodHaar γ))) :=
  ((MeasurePreserving.id _).prod (split2 β γ)).comp ((split2 α _).comp (reindex e))

lemma curry (α β : Type) [Fintype α] [Fintype β] :
    MeasurePreserving (fun f : α × β → UnitAddCircle => fun i j => f (i,j))
      (prodHaar (α × β)) (Measure.pi fun _ : α => prodHaar β) := by
  let e := MeasurableEquiv.curry α β UnitAddCircle
  suffices MeasurePreserving e.symm (Measure.pi fun _ : α => prodHaar β) (prodHaar (α × β))
      from this.symm
  refine ⟨e.symm.measurable,(Measure.pi_eq ?_).symm⟩
  intro s _
  have he : e.symm ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun i : α => Set.univ.pi (fun j : β => s (i,j))) := by
    ext x
    simp [Set.mem_pi,Prod.forall,e]
  rw [MeasurableEquiv.map_apply,he,Measure.pi_pi,Fintype.prod_prod_type]
  exact prod_congr rfl (fun i _ => Measure.pi_pi _ _)

lemma factor {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {μ : Measure X} {ν : Measure Y} {ρ : Measure Z} {f : X → Y} {g : X → Z} {h : Y → Z}
    (hf : MeasurePreserving f μ ν) (hg : MeasurePreserving g μ ρ) (hm : Measurable h)
    (he : ∀ x, h (f x) = g x) : MeasurePreserving h ν ρ := by
  refine ⟨hm,?_⟩
  rw [← hf.map_eq,Measure.map_map hm hf.measurable,show h ∘ f = g from funext he,hg.map_eq]

lemma integral3 {X Y Z T E : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace T] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure X} {ν : Measure Y} {ρ : Measure Z} {σ : Measure T}
    [SFinite μ] [SFinite ν] [SFinite ρ] {f : X × Y × Z → T}
    (hp : MeasurePreserving f (μ.prod (ν.prod ρ)) σ) (F : T → E) (hF : Integrable F σ) :
    (∫ u, F u ∂σ) = ∫ x, ∫ y, ∫ z, F (f (x,y,z)) ∂ρ ∂ν ∂μ := by
  have h := hp.integrable_comp_of_integrable hF
  have he : (∫ u, F u ∂σ) = ∫ p, F (f p) ∂μ.prod (ν.prod ρ) := by
    rw [← hp.map_eq] at hF ⊢
    exact integral_map hp.aemeasurable hF.aestronglyMeasurable
  rw [he,integral_prod (fun p => F (f p)) h]
  apply integral_congr_ae
  filter_upwards [h.prod_right_ae] with x hx
  exact integral_prod _ hx

end Cells

variable {d k : ℕ}

def realMask (h : Mask k d) (w : Vtx) : Vec d :=
  ∑ i : Coeff k, if i.val ⊆ w then Ext.rep (h i) else 0

lemma torus_realMask (h : Mask k d) (w : Vtx) : Ext.torus (realMask h w) = mask h w := by
  let π : Vec d →+ Torus d := AddMonoidHom.mk' Ext.torus Ext.torus_add
  change π _ = _
  rw [realMask,map_sum,mask]
  refine sum_congr rfl (fun i _ => ?_)
  split
  · exact Ext.torus_rep _
  exact map_zero π

lemma measurable_realMask (w : Vtx) : Measurable (fun h : Mask k d => realMask h w) := by
  apply Finset.measurable_fun_sum
  intro i _
  by_cases e : i.val ⊆ w
  · simpa only [if_pos e] using! (Ext.measurable_rep d).comp
      (measurable_pi_apply (X := fun _ : Coeff k => Torus d) i)
  simp only [if_neg e]
  exact measurable_const

#print axioms Cells.split3
#print axioms Cells.curry
#print axioms Cells.integral3
#print axioms torus_realMask
end Cyclic.Sharp.Vertical
