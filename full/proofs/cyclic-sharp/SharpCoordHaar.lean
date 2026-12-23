import SharpCoordHaarGroup

/-! The four-cube distribution is the Haar law of the cube group in
its coordinate presentation, projected by simultaneous evaluation. -/
noncomputable section
namespace Cyclic.Coord.Model
open MeasureTheory Sampling
set_option autoImplicit false
variable {d : ℕ} (G : Model d)

/-- Evaluation of a coset of the cube lattice at all vertices. -/
def fourMap : (cubeModel G 4).Space → (Vertex 4 → G.Space) :=
  Quotient.lift (fun x : (cubeModel G 4).Point => G.fourChart x)
    (fun x y h => funext (fun v => G.project_eq.mpr
      ((Sampling.equiv_iff G 4 x y).mp (QuotientGroup.leftRel_apply.mp h) v)))

@[simp] lemma fourMap_project (x : Vec (dim G 4)) :
    G.fourMap ((cubeModel G 4).project x) = G.fourChart x := rfl

theorem continuous_fourMap : Continuous G.fourMap :=
  (QuotientGroup.isQuotientMap_mk (cubeModel G 4).lattice).continuous_iff.mpr
    G.continuous_fourChart

theorem fourMap_injective : Function.Injective G.fourMap := by
  intro x y h
  obtain ⟨u,rfl⟩ := (cubeModel G 4).project_surjective x
  obtain ⟨v,rfl⟩ := (cubeModel G 4).project_surjective y
  exact (cubeModel G 4).project_eq.mpr ((Sampling.equiv_iff G 4 u v).mpr
    (fun i => G.project_eq.mp (congrFun h i)))

theorem range_fourMap : Set.range G.fourMap = G.fourCubes := by
  ext c
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨u,rfl⟩ := (cubeModel G 4).project_surjective x
    exact G.fourChart_mem _
  intro h
  obtain ⟨x,_,rfl⟩ := G.fourChart_surj h
  exact ⟨(cubeModel G 4).project x,rfl⟩

theorem fourMap_preserving :
    MeasurePreserving G.fourMap (cubeModel G 4).haar G.haarFour := by
  refine ⟨G.continuous_fourMap.measurable,?_⟩
  rw [haar,Measure.map_map G.continuous_fourMap.measurable
    (cubeModel G 4).project_continuous.measurable]
  rfl

lemma fourMap_action (a : Vec (dim G 4)) (x : (cubeModel G 4).Space) :
    G.fourMap ((cubeModel G 4).leftAction a x) =
      fun v => G.leftAction (decode G 4 a v) (G.fourMap x v) := by
  obtain ⟨x,rfl⟩ := (cubeModel G 4).project_surjective x
  rw [leftAction_project,fourMap_project]
  funext v
  exact congrArg G.project (decode_join G 4 a x v)

theorem haarFour_invariant {c : Vertex 4 → Vec d} (hc : G.Cube c) :
    MeasurePreserving (fun (q : Vertex 4 → G.Space) v => G.leftAction (c v) (q v))
      G.haarFour G.haarFour := by
  let T := fun (q : Vertex 4 → G.Space) v => G.leftAction (c v) (q v)
  have hm : Measurable T :=
    (continuous_pi fun v => (G.continuous_leftAction (c v)).comp (continuous_apply v)).measurable
  have he : T ∘ G.fourMap =
      G.fourMap ∘ (cubeModel G 4).leftAction (encode G 4 c) := by
    funext x
    simp only [Function.comp_apply,fourMap_action,decode_encode G 4 hc,T]
  refine ⟨hm,?_⟩
  change Measure.map T G.haarFour = _
  rw [← G.fourMap_preserving.map_eq,Measure.map_map hm G.fourMap_preserving.measurable,he]
  exact (G.fourMap_preserving.comp ((cubeModel G 4).haar_invariant _)).map_eq.trans
    G.fourMap_preserving.map_eq.symm

#print axioms continuous_fourMap
#print axioms fourMap_preserving
#print axioms haarFour_invariant
end Cyclic.Coord.Model
