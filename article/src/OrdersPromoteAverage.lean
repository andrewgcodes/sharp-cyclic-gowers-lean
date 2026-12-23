import OrdersPromoteWidth
import OrdersPromoteTransport
import OrdersControlReweightAverage

/-! The original measure lies on the enlarged cube space. The
translation estimate passes to the enlarged Haar law by successive
central averages. No normality of the old cube subgroup is imposed. -/
noncomputable section
namespace Cyclic.Orders.Nil.Promote
open MeasureTheory
open scoped Classical
set_option autoImplicit false
variable {d j B a : ℕ} {G H : Model d} {π : G.Hom H} {δ : ℝ}
attribute [local instance] Central.cubeBorel

theorem Upgrade.compare (h : Upgrade G H j B π) (hj : 3 ≤ j)
    (hδ : 0 ≤ δ) (hb : Basic G a j B δ)
    {F : Vertex a → G.Space → ℂ} {Q : Vertex a → H.Space → ℂ}
    (hQ : ∀ w, Continuous (Q w)) (hf : ∀ w x, ‖F w x‖ ≤ 1)
    (he : ∀ w x, Q w (π.induced x) = F w x) :
    ‖H.mixed a Q - G.mixed a F‖ ≤ width G a δ := by
  let p := fun q : Vertex a → G.Space => π.induced ∘ q
  have hm : Measurable p := measurable_pi_lambda _ fun w =>
    (π.continuous_induced h.cont).measurable.comp (measurable_pi_apply w)
  let μ := (G.haarCubes a).map p
  have _ : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map hm.aemeasurable
  have hs : ∀ᵐ q ∂μ, q ∈ H.cubes a :=
    (ae_map_iff hm.aemeasurable (H.compact_cubes a).measurableSet).mpr
      ((G.ae_cubes a).mono (fun _ hq => π.maps_cubes hq))
  have hp := H.productAt_continuous hQ
  refine H.average_cube a μ hs (H.productAt Q) hp (G.mixed a F) (width G a δ) ?_
  intro c hc
  obtain ⟨b,hu,hb'⟩ := h.cubes hj hδ hb c hc
  have ht : Continuous (fun q : Vertex a → H.Space =>
      H.productAt Q (fun w => H.leftAction (c w) (q w))) :=
    hp.comp (continuous_pi fun _ => (H.continuous_leftAction _).comp (continuous_apply _))
  have hF (w) : Continuous (F w) := by
    rw [show F w = Q w ∘ π.induced from (funext (he w)).symm]
    exact (hQ w).comp (π.continuous_induced h.cont)
  rw [show μ = _ from rfl,integral_map hm.aemeasurable ht.aestronglyMeasurable]
  simp only [Model.productAt,p,Function.comp_apply,← hu,← π.induced_action,he]
  exact hb' F hF hf

#print axioms Upgrade.compare
end Cyclic.Orders.Nil.Promote
end
