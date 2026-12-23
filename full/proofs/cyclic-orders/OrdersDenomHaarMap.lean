import OrdersDenomQuotSpace
import OrdersNetworkHaar

/-! Push uniform laws down along a homomorphism surjective on each
filtration level. Lattice containment suffices, so finite covers are
included. We lift cube generators before taking lattice quotients. -/

noncomputable section
namespace Cyclic.Orders.Nil.Model
open MeasureTheory
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {a d e : ℕ} {G : Model d} {H : Model e}

namespace Hom
variable (π : G.Hom H) (hc : Continuous π.toFun)
  (hs : ∀ n x, H.level n x → ∃ y, G.level n y ∧ π.toFun y = x)

def induced : G.Space → H.Space :=
  Quotient.lift (fun x : G.Point => H.project (π.toFun x))
    (fun _ _ h => H.project_eq.mpr (π.equiv (QuotientGroup.leftRel_apply.mp h)))

@[simp] theorem induced_project (x : Vec d) :
    π.induced (G.project x) = H.project (π.toFun x) := rfl

include hc in
theorem continuous_induced : Continuous π.induced :=
  (QuotientGroup.isQuotientMap_mk G.lattice).continuous_iff.mpr
    (H.project_continuous.comp hc)

theorem induced_action (z : Vec d) (x : G.Space) :
    π.induced (G.leftAction z x) = H.leftAction (π.toFun z) (π.induced x) := by
  obtain ⟨u,rfl⟩ := G.project_surjective x
  rw [G.leftAction_project,induced_project,π.mul,induced_project,H.leftAction_project]

theorem maps_cubes {q : Vertex a → G.Space} (hq : q ∈ G.cubes a) :
    π.induced ∘ q ∈ H.cubes a := by
  obtain ⟨c,hc,he⟩ := hq
  refine ⟨_,π.cube hc,fun v => ?_⟩
  rw [Function.comp_apply,← he v,induced_project]

include hs

theorem lift_cube {c : Vertex a → Vec e} (hc : H.Cube c) :
    ∃ b : Vertex a → Vec d, G.Cube b ∧ ∀ v, π.toFun (b v) = c v := by
  induction hc with
  | @basic s t hst x hx =>
    obtain ⟨y,hy,he⟩ := hs _ x hx
    refine ⟨_,Cube.basic s t hst hy,fun v => ?_⟩
    simp only [face,apply_ite π.toFun,π.zero,he]
  | mul _ _ ih₁ ih₂ =>
    obtain ⟨b,hb,he⟩ := ih₁
    obtain ⟨b',hb',he'⟩ := ih₂
    exact ⟨_,hb.mul hb',fun v => by rw [π.mul,he,he']⟩
  | inv _ ih =>
    obtain ⟨b,hb,he⟩ := ih
    exact ⟨_,hb.inv,fun v => by rw [π.inv,he]⟩

theorem onto_induced : Function.Surjective π.induced := by
  intro p
  obtain ⟨x,rfl⟩ := H.project_surjective p
  obtain ⟨y,_,hy⟩ := hs 1 x (H.level_one _)
  exact ⟨G.project y,by rw [induced_project,hy]⟩

theorem lift_cubes {q : Vertex a → H.Space} (hq : q ∈ H.cubes a) :
    ∃ p ∈ G.cubes a, π.induced ∘ p = q := by
  obtain ⟨c,hc,he⟩ := hq
  obtain ⟨b,hb,hl⟩ := π.lift_cube hs hc
  refine ⟨_,⟨b,hb,fun _ => rfl⟩,?_⟩
  exact funext fun v => (congrArg H.project (hl v)).trans (he v)

include hc

theorem preserving : MeasurePreserving π.induced G.haar H.haar := by
  have hm := (π.continuous_induced hc).measurable
  have _ := Measure.isProbabilityMeasure_map (μ := G.haar) hm.aemeasurable
  refine ⟨hm,H.haar_unique _ ?_⟩
  intro x
  obtain ⟨y,_,rfl⟩ := hs 1 x (H.level_one _)
  have hT := (H.continuous_leftAction (π.toFun y)).measurable
  have he : H.leftAction (π.toFun y) ∘ π.induced = π.induced ∘ G.leftAction y :=
    funext fun z => (π.induced_action y z).symm
  refine ⟨hT,?_⟩
  rw [Measure.map_map hT hm,he,← Measure.map_map hm (G.haar_invariant y).measurable,
    (G.haar_invariant y).map_eq]

theorem cubes_preserving (a : ℕ) :
    MeasurePreserving (fun q : Vertex a → G.Space => π.induced ∘ q)
      (G.haarCubes a) (H.haarCubes a) := by
  let f := fun q : Vertex a → G.Space => π.induced ∘ q
  have hm : Measurable f := measurable_pi_lambda _ fun v =>
    (π.continuous_induced hc).measurable.comp (measurable_pi_apply v)
  have _ := Measure.isProbabilityMeasure_map (μ := G.haarCubes a) hm.aemeasurable
  refine ⟨hm,H.haarCubes_unique a _ ?_ ?_⟩
  · apply (ae_map_iff hm.aemeasurable (H.compact_cubes a).measurableSet).mpr
    exact (G.ae_cubes a).mono (fun _ hq => π.maps_cubes hq)
  intro c hcy
  obtain ⟨b,hb,he⟩ := π.lift_cube hs hcy
  let T := fun (q : Vertex a → H.Space) v => H.leftAction (c v) (q v)
  let U := fun (q : Vertex a → G.Space) v => G.leftAction (b v) (q v)
  have ht : Measurable T := (H.haarCubes_invariant a hcy).measurable
  have hu : MeasurePreserving U (G.haarCubes a) (G.haarCubes a) := G.haarCubes_invariant a hb
  have hcomp : T ∘ f = f ∘ U := by
    funext q v
    change H.leftAction (c v) (π.induced (q v)) = π.induced (G.leftAction (b v) (q v))
    rw [induced_action,he]
  refine ⟨ht,?_⟩
  rw [Measure.map_map ht hm,hcomp,← Measure.map_map hm hu.measurable,hu.map_eq]

#print axioms lift_cube
#print axioms preserving
#print axioms cubes_preserving
end Hom
end Cyclic.Orders.Nil.Model
end
