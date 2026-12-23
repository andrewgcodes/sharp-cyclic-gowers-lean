import OrdersPartnersConditionalTranslate

noncomputable section
namespace Cyclic.Orders.Nil
open MeasureTheory Filter Topology
open scoped Classical BigOperators ComplexConjugate ENNReal
set_option autoImplicit false

variable {d : ℕ} {G : Model d} {X : Type} [TopologicalSpace X] [MeasurableSpace X]
variable {μ : Measure X} {π : X → G.Space} {F : X → ℂ} {B B' : G.Readout}

namespace Lifts

variable [CompactSpace X] [BorelSpace X] [IsProbabilityMeasure μ]
variable (h : Lifts G μ π)

include h

/-- The oscillation of the conditional mean is bounded almost everywhere
by the uniform oscillation of the lifted readout. -/
theorem continuous_rep (hf : Continuous F) (hb : ∀ x, ‖F x‖ ≤ 1) :
    ∃ B : G.Readout, (∀ y, ‖B y‖ ≤ 1) ∧
      (μ[F | MeasurableSpace.comap π inferInstance] =ᵐ[μ] (fun x => B (π x))) := by
  obtain ⟨b,hbm,hbu,hbc⟩ := Sharp.Transfer.projected_rep μ π hb
  have hi := Integrable.of_bound (μ := μ) hf.aestronglyMeasurable 1 (ae_of_all _ hb)
  obtain ⟨R,hR,h₀,hm,he⟩ := h.lift
  let H : C(Vec d,C(X,ℂ)) :=
    ContinuousMap.curry (⟨F ∘ Function.uncurry R, hf.comp hR⟩ : C(Vec d × X,ℂ))
  let ω : Vec d → ℝ := fun v => dist (H v) (H 0)
  have hw : Continuous ω := H.continuous.dist continuous_const
  have hz : ω 0 = 0 := dist_self _
  have hosc (v : Vec d) : ∀ᵐ y ∂G.haar, dist (b (G.leftAction v y)) (b y) ≤ ω v := by
    refine Smooth.estimate h.mp hf.measurable hi hbm hbc (hm v) v (he v) ?_
    intro x
    have hx := ContinuousMap.dist_apply_le_dist (f := H v) (g := H 0) x
    change dist (F (R v x)) (F (R 0 x)) ≤ ω v at hx
    rwa [h₀] at hx
  obtain ⟨B,hB,hbB⟩ := Smooth.recover hbm hbu hw hz hosc
  exact ⟨B,hB,hbc.trans (h.mp.quasiMeasurePreserving.ae hbB)⟩

theorem average (hf : Continuous F) (hb : ∀ x, ‖F x‖ ≤ 1) :
    ∃ B : G.Readout, (∀ y, ‖B y‖ ≤ 1) ∧ Conditional G μ π F B := by
  obtain ⟨B,hu,he⟩ := h.continuous_rep hf hb
  have hi := Integrable.of_bound (μ := μ) hf.aestronglyMeasurable 1 (ae_of_all _ hb)
  have hp := Sharp.Transfer.pairings_of_conditional h.mp hi B.continuous.measurable he
  refine ⟨B,hu,?_⟩
  intro A
  have H := congrArg (starRingEnd ℂ) (hp A A.continuous).symm
  simp only [← integral_conj,map_mul,Complex.conj_conj] at H
  simpa only [Model.pairing,mul_comm] using H

#print axioms continuous_rep
#print axioms average
end Lifts

end Cyclic.Orders.Nil
end
