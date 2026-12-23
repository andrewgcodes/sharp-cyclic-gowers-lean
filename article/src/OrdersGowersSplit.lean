import OrdersGowersDerivs
import Mathlib.MeasureTheory.Integral.Pi

/-! Splitting off the leading direction under the product probability.
All statements include the empty tail. -/
noncomputable section
namespace Cyclic.Orders.Toral
open MeasureTheory Sharp
open scoped Classical ComplexConjugate BigOperators ENNReal
set_option autoImplicit false
variable {X : Type} [AddCommGroup X] [MeasurableSpace X] {J t : ℕ}
variable {f g : X → ℂ} {F : Args J X → X → ℂ}


theorem derivs_param [MeasurableAdd₂ X] (J : ℕ) {Y : Type} [MeasurableSpace Y]
    {F : Y → X → ℂ} (hf : Measurable (Function.uncurry F)) :
    Measurable (fun p : Y × Args J X × X => derivs (F p.1) p.2.1 p.2.2) := by
  unfold derivs Gowers.cube
  apply Finset.measurable_fun_prod
  intro w _
  have hm : Measurable (fun p : Y × Args J X × X => Gowers.vertex p.2.1 p.2.2 w) :=
    measurable_snd.snd.add (w.measurable_fun_sum fun i _ =>
      (measurable_pi_apply i).comp measurable_snd.fst)
  have hh : Measurable (fun p : Y × Args J X × X => F p.1 (Gowers.vertex p.2.1 p.2.2 w)) :=
    hf.comp (measurable_fst.prodMk hm)
  unfold Gowers.twist
  split
  · exact hh
  · exact Complex.continuous_conj.measurable.comp hh

section Split
omit [AddCommGroup X]
variable (m : Measure X) [IsProbabilityMeasure m]

theorem integral_cons {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Args (J+1) X → E} (hf : Integrable f (law m (J+1))) :
    (∫ a, f a ∂law m (J+1)) = ∫ b, ∫ u, f (Fin.cons u b) ∂m ∂law m J := by
  have hp := (measurePreserving_piFinSuccAbove (fun _ : Fin (J+1) => m) 0).symm
  refine (hp.integral_comp' f).symm.trans ((integral_prod_symm _
    (hp.integrable_comp_of_integrable hf)).trans ?_)
  simp only [Function.comp_apply,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,
    Equiv.coe_fn_mk,Fin.insertNth_zero]
  rfl

end Split

theorem score_zero (m : Measure X) [IsProbabilityMeasure m] (i : Torus t →+ X) (f : X → ℂ) :
    score m i (derivs (J := 0) f) = energy m i f := by
  simp [score,derivs_zero]

#print axioms derivs_param
#print axioms integral_cons
#print axioms score_zero

end Cyclic.Orders.Toral
end
