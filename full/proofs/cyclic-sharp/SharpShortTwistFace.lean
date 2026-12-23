import SharpShortTwistDefs

/-! Discard one cube direction by retaining the opposite endpoint
as an independent sample. The finite measure of the three-cube event
follows from its base and three singletons. -/
noncomputable section
namespace Cyclic.Sharp.Thick
open MeasureTheory Finset
open scoped Classical ENNReal
set_option autoImplicit false

section
variable {G : Type} [MeasurableSpace G]

lemma tail_preserving (μ : Measure G) [SigmaFinite μ] :
    MeasurePreserving (Reflect.tail (G := G)) (Reflect.shared μ)
      (Measure.pi (fun _ : Fin 3 => μ)) := by
  have h := (measurePreserving_piFinSuccAbove (α := fun _ : Fin 3 => G)
    (fun _ => μ) 0).symm (MeasurableEquiv.piFinSuccAbove _ _)
  have h' := (measurePreserving_finTwoArrow μ).symm MeasurableEquiv.finTwoArrow
  convert h.comp ((MeasurePreserving.id μ).prod h') using 1
  funext z i
  fin_cases i <;> rfl
  rfl

variable [AddCommGroup G] [MeasurableAdd₂ G]

def face3 (z : Star.Param G) : Params G × G :=
  ((Reflect.tail (Reflect.others 0 z),z.1),z.1+Reflect.dirs z 0)

theorem face3_preserving (μ : Measure G) [SigmaFinite μ] [μ.IsAddLeftInvariant] :
    MeasurePreserving face3 (Star.law μ) ((paramMeasure μ).prod μ) := by
  let : SigmaFinite (Reflect.shared μ) := inferInstanceAs (SigmaFinite (μ.prod (μ.prod μ)))
  have h := Measure.measurePreserving_swap (μ := μ.prod μ) (ν := Reflect.shared μ)
  have h' := (measurePreserving_prodAssoc (Reflect.shared μ) μ μ).symm MeasurableEquiv.prodAssoc
  exact (((tail_preserving μ).prod (MeasurePreserving.id μ)).prod
    (MeasurePreserving.id μ)).comp (h'.comp (h.comp (Reflect.split_preserving μ 0)))

theorem corners_preserving (μ : Measure G) [SigmaFinite μ] [μ.IsAddLeftInvariant] :
    MeasurePreserving (fun z : Params G => (z.2,fun i => z.2 + z.1 i)) (paramMeasure μ)
      (μ.prod (Measure.pi (fun _ : Fin 3 => μ))) := by
  let f := fun x : G => fun h : Fin 3 → G => fun i => x + h i
  have hm : Measurable (Function.uncurry f) :=
    measurable_pi_lambda _ fun i => measurable_fst.add ((measurable_pi_apply i).comp measurable_snd)
  have hs := (MeasurePreserving.id μ).skew_product hm (μc := Measure.pi (fun _ => μ))
    (μd := Measure.pi (fun _ => μ)) (Filter.Eventually.of_forall fun x =>
      (measurePreserving_pi _ _ (fun _ : Fin 3 => measurePreserving_add_left μ x)).map_eq)
  exact hs.comp Measure.measurePreserving_swap

end

variable {d m : ℕ} {M : Matrix (Fin m) (Fin d) ℤ} {D : Set (Ext M)}

lemma event_finite (hD : MeasurableSet D) (hfin : Ext.μ M D ≠ ∞) :
    paramMeasure (Ext.μ M) (event D) ≠ ∞ := by
  let P := Set.univ.pi (fun _ : Fin 3 => D)
  have hp : MeasurableSet P := MeasurableSet.univ_pi (fun _ => hD)
  let f := fun z : Params (Ext M) => (z.2,fun i => z.2 + z.1 i)
  have hs : event D ⊆ f ⁻¹' (D ×ˢ P) := by
    intro z hz
    exact ⟨by simpa only [Gowers.vertex_empty] using hz ∅,
      fun i _ => by simpa only [Gowers.vertex_singleton] using hz {i}⟩
  refine ne_top_of_le_ne_top ?_ (measure_mono hs)
  unfold f P
  rw [(corners_preserving (Ext.μ M)).measure_preimage (hD.prod hp).nullMeasurableSet,
    Measure.prod_prod,Measure.pi_pi]
  exact ENNReal.mul_ne_top hfin (ENNReal.prod_ne_top fun _ _ => hfin)

lemma face3_sub (D : Set (Ext M)) :
    Reflect.internal D ⊆ face3 ⁻¹' (event D ×ˢ D) := by
  intro z hz
  refine ⟨fun w => ?_,?_⟩
  · let e : Fin 3 ↪ Fin 4 := ⟨(0 : Fin 4).succAbove,Fin.succAbove_right_injective⟩
    have h := hz (w.map e)
    simp only [Reflect.vertex,Gowers.vertex,sum_map] at h
    simp only [face3,Gowers.vertex,Reflect.tail_others]
    exact h
  · simpa only [Reflect.vertex,Gowers.vertex_singleton,face3] using hz {0}

theorem face3_le (hD : MeasurableSet D) :
    Star.law (Ext.μ M) (Reflect.internal D) ≤
      paramMeasure (Ext.μ M) (event D) * Ext.μ M D := by
  refine (measure_mono (face3_sub D)).trans_eq ?_
  rw [(face3_preserving _).measure_preimage ((event_measurable hD).prod hD).nullMeasurableSet,
    Measure.prod_prod]

theorem discard_direction (hD : MeasurableSet D) (hfin : Ext.μ M D ≠ ∞)
    {δ : ℝ} (hδ : 0 ≤ δ) (hc : ENNReal.ofReal δ ≤ Star.law (Ext.μ M) (Reflect.internal D)) :
    δ ≤ count M D * (Ext.μ M).real D := by
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (event_finite hD hfin) hfin)
    (hc.trans (face3_le hD))
  rw [ENNReal.toReal_ofReal hδ,ENNReal.toReal_mul] at h
  exact h

#print axioms face3_preserving
#print axioms event_finite
#print axioms discard_direction
end Cyclic.Sharp.Thick
end
