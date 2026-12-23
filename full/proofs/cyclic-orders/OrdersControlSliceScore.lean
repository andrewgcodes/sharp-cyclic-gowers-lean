import OrdersControlSlices

/-! Disintegrating the parameter integral at its last coordinate gives
the slice scores. At the second level this is the desired integral
of squared partial masses without any choice of a slice frequency. -/
noncomputable section
namespace Cyclic.Orders.Toral.Slices
open Sharp MeasureTheory
set_option autoImplicit false
variable {X : Type} [AddCommGroup X] [MeasurableSpace X] [MeasurableAdd₂ X]
  {t : ℕ} {f : X → X → ℂ}

omit [MeasurableAdd₂ X] in
lemma last_split (j : ℕ) (a : X) (z : Args j X) :
    stage f (j+1) ((MeasurableEquiv.piFinSuccAbove
      (fun _ : Fin (j+1) => X) (Fin.last j)).symm (a,z)) = derivs (f a) z := by
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,
    Equiv.coe_fn_mk,stage,Fin.insertNth_apply_same]
  have he : Fin.init ((Fin.last j).insertNth (α := fun _ => X) a z) = z := by
    funext l
    change (Fin.last j).insertNth (α := fun _ => X) a z l.castSucc = _
    rw [← Fin.succAbove_last_apply,Fin.insertNth_apply_succAbove]
  rw [he]

variable (m : Measure X) [IsProbabilityMeasure m] (i : Torus t →+ X) (hi : Measurable i)
include hi

theorem score_stage (j : ℕ) (hf : Measurable (Function.uncurry f)) (hb : ∀ a x, ‖f a x‖ ≤ 1) :
    score m i (stage f (j+1)) = (∫ a, score m i (derivs (J := j) (f a)) ∂m) ∧
      Integrable (fun a => score m i (derivs (J := j) (f a))) m := by
  let U := fun z : Args (j+1) X => energy m i (stage f (j+1) z)
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (j+1) => X) (Fin.last j)).symm
  have hp : MeasurePreserving e (m.prod (law m j)) (law m (j+1)) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (j+1) => m) (Fin.last j)).symm
  have hint : Integrable (U ∘ e) (m.prod (law m j)) :=
    hp.integrable_comp_of_integrable (score_integrable m hi (measurable hf (j+1)) (unit hb))
  have he : (fun a => ∫ z, (U ∘ e) (a,z) ∂law m j) =
      (fun a => score m i (derivs (J := j) (f a))) := by
    funext a
    simp only [U,e,Function.comp_apply,last_split,score]
  refine ⟨?_,he ▸ hint.integral_prod_left⟩
  exact (hp.integral_comp' U).symm.trans ((integral_prod _ hint).trans (congrArg _ he))

variable [m.IsAddLeftInvariant]

theorem start (j : ℕ) (hf : Measurable (Function.uncurry f)) (hb : ∀ a x, ‖f a x‖ ≤ 1) :
    (∫ a, ‖avg m (j+1) (f a)‖ ∂m) ≤ score m i (stage f (j+1)) := by
  obtain ⟨he,hit⟩ := score_stage m i hi j hf hb
  rw [he]
  exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _) hit
    (Filter.Eventually.of_forall fun a => avg_le_score m j hi hf.of_uncurry_left (hb a))

theorem finish (hf : Measurable (Function.uncurry f)) (hb : ∀ a x, ‖f a x‖ ≤ 1) :
    score m i (stage f 2) = ∫ a, ∑' l, power m i (f a) l ^ 2 ∂m := by
  rw [(score_stage m i hi 1 hf hb).1]
  refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
  change score m i (derivs (J := 0+1) (f a)) = _
  rw [derivs_succ]
  have h := derivs_family 0 (f := f a) hf.of_uncurry_left (hb a)
  rw [score_more m hi h.meas h.unit,squares]
  simp [derivs_zero]

#print axioms score_stage
#print axioms start
#print axioms finish
end Cyclic.Orders.Toral.Slices
