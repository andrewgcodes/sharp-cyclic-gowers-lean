import OrdersNetworkCube
import OrdersCoordMetric
import SharpCoordHaarDefs

/-! Uniform laws on a filtered nilmanifold and its spaces of projected
cubes. Each real cube coordinate has an independent unit interval before
lattice projection, including the constant Boolean coefficient. -/
noncomputable section
namespace Cyclic.Orders.Nil
open MeasureTheory Finset
export Cyclic.Coord (cell cellMeasure cell_mem measurableSet_cell cellMeasure_eq cell_prob)
set_option autoImplicit false
variable {d : ℕ}

namespace Model
variable (G : Model d)

instance spaceMeasurable : MeasurableSpace G.Space := borel G.Space
instance spaceBorel : BorelSpace G.Space := ⟨rfl⟩

def haar : Measure G.Space := (cellMeasure d).map G.project

lemma project_preserving : MeasurePreserving G.project (cellMeasure d) G.haar :=
  ⟨G.project_continuous.measurable,rfl⟩

instance haar_prob : IsProbabilityMeasure G.haar where
  measure_univ := by
    rw [haar,Measure.map_apply G.project_continuous.measurable MeasurableSet.univ,
      Set.preimage_univ,measure_univ]

def leftAction (g : Vec d) (x : G.Space) : G.Space := G.ofVec g • x

@[simp] lemma leftAction_project (g x : Vec d) :
    G.leftAction g (G.project x) = G.project (G.mul g x) := rfl

lemma continuous_leftAction (g : Vec d) : Continuous (G.leftAction g) :=
  continuous_const_smul _

lemma continuous_action : Continuous (fun z : Vec d × G.Space => G.leftAction z.1 z.2) := by
  have hc : Continuous G.ofVec := continuous_id
  exact (hc.comp continuous_fst).smul continuous_snd

variable (a : ℕ)

def cubes : Set (Vertex a → G.Space) :=
  {q | ∃ f, G.Cube f ∧ ∀ u, G.project (f u) = q u}

def cubeChart (x : Vec (Sampling.dim G a)) (v : Vertex a) :=
  G.project (Sampling.decode G a x v)

lemma continuous_cubeChart : Continuous (G.cubeChart a) := by
  apply continuous_pi
  intro v
  apply G.project_continuous.comp
  apply continuous_pi
  intro i
  exact continuous_finsetSum _ fun _ _ => (continuous_apply _).mul continuous_const

lemma cubeChart_mem (x : Vec (Sampling.dim G a)) : G.cubeChart a x ∈ G.cubes a :=
  ⟨_,Sampling.decode_cube G a x,fun _ => rfl⟩

theorem cubeChart_surj {q : Vertex a → G.Space} (h : q ∈ G.cubes a) :
    ∃ x ∈ cell (Sampling.dim G a), G.cubeChart a x = q := by
  obtain ⟨f,hf,he⟩ := h
  obtain ⟨x,hx,hbox⟩ := (Sampling.cubeModel G a).fundamental (Sampling.encode G a f)
  refine ⟨x,(cell_mem _).mpr hbox,?_⟩
  funext v
  have hv := (Sampling.equiv_iff G a _ _).mp hx.symm v
  rw [Sampling.decode_encode G a hf] at hv
  exact (G.project_eq.mpr hv).trans (he v)

theorem compact_cubes : IsCompact (G.cubes a) := by
  have he : G.cubes a = G.cubeChart a '' Set.Icc 0 1 := by
    apply Set.Subset.antisymm
    · intro q h
      obtain ⟨x,hx,rfl⟩ := G.cubeChart_surj a h
      have hb := (cell_mem _).mp hx
      exact ⟨x,⟨fun i => (hb i).1,fun i => (hb i).2.le⟩,rfl⟩
    · rintro _ ⟨x,_,rfl⟩
      exact G.cubeChart_mem a x
  rw [he]
  exact isCompact_Icc.image (G.continuous_cubeChart a)

def haarCubes : Measure (Vertex a → G.Space) :=
  (cellMeasure (Sampling.dim G a)).map (G.cubeChart a)

lemma cubeChart_preserving :
    MeasurePreserving (G.cubeChart a) (cellMeasure (Sampling.dim G a)) (G.haarCubes a) :=
  ⟨(G.continuous_cubeChart a).measurable,rfl⟩

instance haarCubes_prob : IsProbabilityMeasure (G.haarCubes a) where
  measure_univ := by
    rw [haarCubes,Measure.map_apply (G.continuous_cubeChart a).measurable MeasurableSet.univ,
      Set.preimage_univ,measure_univ]

theorem ae_cubes : ∀ᵐ q ∂G.haarCubes a, q ∈ G.cubes a := by
  apply (ae_map_iff (G.continuous_cubeChart a).measurable.aemeasurable
    (G.compact_cubes a).measurableSet).mpr
  exact Filter.Eventually.of_forall (G.cubeChart_mem a)

#print axioms haar_prob
#print axioms compact_cubes
#print axioms haarCubes_prob
#print axioms ae_cubes
end Model
end Cyclic.Orders.Nil
end
