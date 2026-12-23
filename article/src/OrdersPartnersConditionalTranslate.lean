import OrdersPartnersConditionalRegular
import SharpControlProjectionCond

noncomputable section
namespace Cyclic.Orders.Nil
open MeasureTheory Filter Topology
open scoped Classical BigOperators ComplexConjugate ENNReal
set_option autoImplicit false

variable {d : ℕ} {G : Model d} {X : Type} [TopologicalSpace X] [MeasurableSpace X]
variable {μ : Measure X} {π : X → G.Space} {F : X → ℂ} {B B' : G.Readout}

namespace Smooth

variable {b : G.Space → ℂ}

omit [TopologicalSpace X] in
lemma set_change {U : X → X} (hU : MeasurePreserving U μ μ)
    (hF : Measurable F) {S T : Set X} (ht : MeasurableSet T)
    (he : ∀ x, x ∈ S ↔ U x ∈ T) :
    (∫ x in S, F (U x) ∂μ) = ∫ x in T, F x ∂μ := by
  have hh := setIntegral_map (μ := μ) ht hF.aestronglyMeasurable hU.measurable.aemeasurable
  rw [hU.map_eq,show U ⁻¹' T = S from Set.ext fun x => (he x).symm] at hh
  exact hh.symm

omit [TopologicalSpace X] in
lemma translated [IsProbabilityMeasure μ] (hπ : Measurable π) (hf : Measurable F)
    (hfi : Integrable F μ) (hb : Measurable b)
    (hc : μ[F | MeasurableSpace.comap π inferInstance] =ᵐ[μ] b ∘ π)
    {U : X → X} (hU : MeasurePreserving U μ μ) (v : Vec d)
    (he : ∀ x, π (U x) = G.leftAction v (π x)) :
    μ[F ∘ U | MeasurableSpace.comap π inferInstance] =ᵐ[μ]
      (fun x => b (G.leftAction v (π x))) := by
  have hm := hπ.comap_le
  have hmπ : Measurable[MeasurableSpace.comap π inferInstance] π := Measurable.of_comap_le le_rfl
  have hbπ : Measurable[MeasurableSpace.comap π inferInstance] (fun x => b (G.leftAction v (π x))) :=
    hb.comp ((G.continuous_leftAction v).measurable.comp hmπ)
  have hi : Integrable (b ∘ π) μ := integrable_condExp.congr hc
  have hit : Integrable (fun x => b (G.leftAction v (π x))) μ := by
    simpa only [Function.comp_def,he] using hU.integrable_comp_of_integrable hi
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hm (hU.integrable_comp_of_integrable hfi)
    (fun _ _ _ => hit.integrableOn) ?_ hbπ.stronglyMeasurable.aestronglyMeasurable
  intro S hS _
  obtain ⟨V,hV,hVS⟩ := MeasurableSpace.measurableSet_comap.mp hS
  let T := π ⁻¹' (G.leftAction (G.inv v) ⁻¹' V)
  have ht : MeasurableSet[MeasurableSpace.comap π inferInstance] T := hmπ ((G.continuous_leftAction _).measurable hV)
  have he' (x) : x ∈ S ↔ U x ∈ T := by
    rw [← hVS]
    simp only [T,Set.mem_preimage,he,G.action_inv_left]
  have h₁ := set_change hU (hb.comp hπ) (hm _ ht) he'
  have h₂ := set_change hU hf (hm _ ht) he'
  rw [← setIntegral_condExp hm hfi ht,integral_congr_ae (ae_restrict_of_ae hc)] at h₂
  simpa only [Function.comp_def,he] using h₁.trans h₂.symm

omit [TopologicalSpace X] in
lemma estimate [IsProbabilityMeasure μ] (hπ : MeasurePreserving π μ G.haar)
    (hf : Measurable F) (hfi : Integrable F μ) (hb : Measurable b)
    (hc : μ[F | MeasurableSpace.comap π inferInstance] =ᵐ[μ] b ∘ π)
    {U : X → X} (hU : MeasurePreserving U μ μ) (v : Vec d)
    (he : ∀ x, π (U x) = G.leftAction v (π x)) {t : ℝ}
    (ht : ∀ x, dist (F (U x)) (F x) ≤ t) :
    ∀ᵐ y ∂G.haar, dist (b (G.leftAction v y)) (b y) ≤ t := by
  have hm := measurableSet_le ((hb.comp (G.continuous_leftAction v).measurable).dist hb)
    (measurable_const (a := t))
  rw [← hπ.map_eq]
  apply (ae_map_iff hπ.measurable.aemeasurable hm).mpr
  have he' := translated hπ.measurable hf hfi hb hc hU v he
  have hbound : ∀ᵐ x ∂μ, ‖((F ∘ U) - F) x‖ ≤ t :=
    ae_of_all _ fun x => by simpa only [dist_eq_norm_sub,Pi.sub_apply,Function.comp_apply] using ht x
  have hsub := condExp_sub (hU.integrable_comp_of_integrable hfi) hfi (MeasurableSpace.comap π inferInstance)
  filter_upwards [ae_bdd_norm_condExp_of_ae_bdd_norm (m := MeasurableSpace.comap π inferInstance) hbound,hsub,he',hc]
    with x hx hdiff h₁ h₂
  rw [hdiff,Pi.sub_apply,h₁,h₂] at hx
  exact (dist_eq_norm_sub _ _).le.trans hx

#print axioms translated
#print axioms estimate
end Smooth

end Cyclic.Orders.Nil
end
