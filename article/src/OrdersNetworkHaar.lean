import OrdersNetworkHaarCubes
import OrdersNetworkHaarUnique

/-! Characterization of the Haar cube law by support and invariance.
The law at any one vertex is Haar probability on the original model. -/

noncomputable section
namespace Cyclic.Orders.Nil.Model
open MeasureTheory Sampling
open scoped Classical
set_option autoImplicit false
variable {d : ℕ} (G : Model d) (a : ℕ)

theorem cubeMap_embedding : MeasurableEmbedding (G.cubeMap a) :=
  (G.continuous_cubeMap a).measurable.measurableEmbedding (G.cubeMap_injective a)

theorem haarCubes_unique (μ : Measure (Vertex a → G.Space)) [IsProbabilityMeasure μ]
    (hs : ∀ᵐ q ∂μ, q ∈ G.cubes a)
    (h : ∀ c : Vertex a → Vec d, G.Cube c →
      MeasurePreserving (fun (q : Vertex a → G.Space) v => G.leftAction (c v) (q v)) μ μ) :
    μ = G.haarCubes a := by
  let M := cubeModel G a
  let f := G.cubeMap a
  have hf : MeasurableEmbedding f := G.cubeMap_embedding a
  let ν := μ.map hf.invFun
  let _ : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hf.measurable_invFun.aemeasurable
  have he : ν.map f = μ := by
    rw [show ν = μ.map hf.invFun from rfl,Measure.map_map hf.measurable hf.measurable_invFun]
    have hcomp : f ∘ hf.invFun =ᵐ[μ] id := by
      filter_upwards [hs] with q hq
      rw [← G.range_cubeMap a] at hq
      obtain ⟨p,rfl⟩ := hq
      exact congrArg f (hf.leftInverse_invFun p)
    rw [Measure.map_congr hcomp,Measure.map_id]
  have hv : ν = M.haar := by
    apply M.haar_unique
    intro u
    have hm := (M.continuous_leftAction u).measurable
    let T := fun (q : Vertex a → G.Space) v => G.leftAction (decode G a u v) (q v)
    have ht : MeasurePreserving T μ μ := h _ (decode_cube G a u)
    have hc : f ∘ M.leftAction u = T ∘ f := funext (G.cubeMap_action a u)
    refine ⟨hm,hf.map_injective ?_⟩
    rw [Measure.map_map hf.measurable hm,hc,← Measure.map_map ht.measurable hf.measurable,he,
      ht.map_eq]
  rw [← he,hv]
  exact (G.cubeMap_preserving a).map_eq

theorem marginal (v : Vertex a) :
    MeasurePreserving (fun q : Vertex a → G.Space => q v) (G.haarCubes a) G.haar := by
  let f := fun q : Vertex a → G.Space => q v
  have hf : Measurable f := measurable_pi_apply v
  let _ : IsProbabilityMeasure ((G.haarCubes a).map f) :=
    Measure.isProbabilityMeasure_map hf.aemeasurable
  refine ⟨hf,G.haar_unique ((G.haarCubes a).map f) ?_⟩
  intro u
  have hm := (G.continuous_leftAction u).measurable
  have ht := G.haarCubes_invariant a (Cube.const G u)
  have he : G.leftAction u ∘ f =
      f ∘ (fun (q : Vertex a → G.Space) w => G.leftAction u (q w)) := rfl
  refine ⟨hm,?_⟩
  rw [Measure.map_map hm hf,he,← Measure.map_map hf ht.measurable,ht.map_eq]

#print axioms haar_invariant
#print axioms haarCubes_invariant
#print axioms haarCubes_unique
#print axioms marginal
end Cyclic.Orders.Nil.Model
end
