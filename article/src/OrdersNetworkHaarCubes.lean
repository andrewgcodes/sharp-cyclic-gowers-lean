import OrdersNetworkHaarGroup

/-! The image of the cube-group lattice quotient is precisely the
set of projected cubes. Multiplying by any real cube preserves its law. -/

noncomputable section
namespace Cyclic.Orders.Nil.Model
open MeasureTheory Sampling
open scoped Classical
set_option autoImplicit false
variable {d : ℕ} (G : Model d) (a : ℕ)

def cubeMap : (cubeModel G a).Space → (Vertex a → G.Space) :=
  Quotient.lift (fun x : (cubeModel G a).Point => G.cubeChart a x)
    (fun x y h => funext (fun v => G.project_eq.mpr
      ((Sampling.equiv_iff G a x y).mp (QuotientGroup.leftRel_apply.mp h) v)))

@[simp] lemma cubeMap_project (x : Vec (dim G a)) :
    G.cubeMap a ((cubeModel G a).project x) = G.cubeChart a x := rfl

theorem continuous_cubeMap : Continuous (G.cubeMap a) :=
  (QuotientGroup.isQuotientMap_mk (cubeModel G a).lattice).continuous_iff.mpr
    (G.continuous_cubeChart a)

theorem cubeMap_injective : Function.Injective (G.cubeMap a) := by
  intro x y h
  obtain ⟨u,rfl⟩ := (cubeModel G a).project_surjective x
  obtain ⟨v,rfl⟩ := (cubeModel G a).project_surjective y
  exact (cubeModel G a).project_eq.mpr ((Sampling.equiv_iff G a u v).mpr
    (fun i => G.project_eq.mp (congrFun h i)))

theorem range_cubeMap : Set.range (G.cubeMap a) = G.cubes a := by
  ext c
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨u,rfl⟩ := (cubeModel G a).project_surjective x
    exact G.cubeChart_mem a _
  intro h
  obtain ⟨x,_,hx⟩ := G.cubeChart_surj a h
  exact ⟨(cubeModel G a).project x,hx⟩

theorem cubeMap_preserving :
    MeasurePreserving (G.cubeMap a) (cubeModel G a).haar (G.haarCubes a) := by
  refine ⟨(G.continuous_cubeMap a).measurable,?_⟩
  rw [haar,Measure.map_map (G.continuous_cubeMap a).measurable
    (cubeModel G a).project_continuous.measurable]
  rfl

lemma cubeMap_action (u : Vec (dim G a)) (x : (cubeModel G a).Space) :
    G.cubeMap a ((cubeModel G a).leftAction u x) =
      fun v => G.leftAction (decode G a u v) (G.cubeMap a x v) := by
  obtain ⟨x,rfl⟩ := (cubeModel G a).project_surjective x
  rw [leftAction_project,cubeMap_project]
  funext v
  exact congrArg G.project (decode_join G a u x v)

theorem haarCubes_invariant {c : Vertex a → Vec d} (hc : G.Cube c) :
    MeasurePreserving (fun (q : Vertex a → G.Space) v => G.leftAction (c v) (q v))
      (G.haarCubes a) (G.haarCubes a) := by
  let T := fun (q : Vertex a → G.Space) v => G.leftAction (c v) (q v)
  have hm : Measurable T :=
    (continuous_pi fun v => (G.continuous_leftAction (c v)).comp (continuous_apply v)).measurable
  have he : T ∘ G.cubeMap a =
      G.cubeMap a ∘ (cubeModel G a).leftAction (encode G a c) := by
    funext x
    simp only [Function.comp_apply,cubeMap_action,decode_encode G a hc,T]
  refine ⟨hm,?_⟩
  change Measure.map T (G.haarCubes a) = _
  rw [← (G.cubeMap_preserving a).map_eq,Measure.map_map hm
    (G.cubeMap_preserving a).measurable,he]
  exact ((G.cubeMap_preserving a).comp ((cubeModel G a).haar_invariant _)).map_eq.trans
    (G.cubeMap_preserving a).map_eq.symm

#print axioms continuous_cubeMap
#print axioms cubeMap_preserving
#print axioms haarCubes_invariant
end Cyclic.Orders.Nil.Model
end
