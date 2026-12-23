import ShortSampleGroup
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! Uniform coordinates on a nilmanifold and on its four-cubes. The coefficient
model has one real coordinate per allowed upper-face term. -/
noncomputable section
namespace Cyclic.Coord
open MeasureTheory Finset
set_option autoImplicit false
variable {d : ℕ}

def cell (d : ℕ) : Set (Vec d) := Set.univ.pi (fun _ => Set.Ico (0:ℝ) 1)
def cellMeasure (d : ℕ) : Measure (Vec d) := volume.restrict (cell d)

lemma cell_mem (x : Vec d) : x ∈ cell d ↔ InBox x := by
  simp [cell,Set.mem_pi,InBox]
lemma measurableSet_cell (d : ℕ) : MeasurableSet (cell d) :=
  MeasurableSet.pi Set.countable_univ fun _ _ => measurableSet_Ico

lemma cellMeasure_eq (d : ℕ) :
    cellMeasure d = Measure.pi (fun _ : Fin d => volume.restrict (Set.Ico (0:ℝ) 1)) := by
  rw [cellMeasure,cell,volume_pi,Measure.restrict_pi_pi]

instance cell_prob (d : ℕ) : IsProbabilityMeasure (cellMeasure d) where
  measure_univ := by
    rw [cellMeasure,Measure.restrict_apply_univ,cell,volume_pi,Measure.pi_pi]
    simp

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

def fourCubes : Set (Vertex 4 → G.Space) :=
  {q | ∃ f, G.Cube f ∧ ∀ u, G.project (f u) = q u}

def fourChart (x : Vec (Sampling.dim G 4)) (v : Vertex 4) :=
  G.project (Sampling.decode G 4 x v)

lemma continuous_fourChart : Continuous G.fourChart := by
  apply continuous_pi
  intro v
  apply G.project_continuous.comp
  apply continuous_pi
  intro i
  exact continuous_finsetSum _ fun s _ => (continuous_apply _).mul continuous_const

lemma fourChart_mem (x : Vec (Sampling.dim G 4)) : G.fourChart x ∈ G.fourCubes :=
  ⟨_,Sampling.decode_cube G 4 x,fun _ => rfl⟩

theorem fourChart_surj {q : Vertex 4 → G.Space} (h : q ∈ G.fourCubes) :
    ∃ x ∈ cell (Sampling.dim G 4), G.fourChart x = q := by
  obtain ⟨f,hf,he⟩ := h
  obtain ⟨x,hx,hbox⟩ := (Sampling.cubeModel G 4).fundamental (Sampling.encode G 4 f)
  refine ⟨x,(cell_mem _).mpr hbox,?_⟩
  funext v
  have hv := (Sampling.equiv_iff G 4 _ _).mp hx.symm v
  rw [Sampling.decode_encode G 4 hf] at hv
  exact (G.project_eq.mpr hv).trans (he v)

theorem compact_fourCubes : IsCompact G.fourCubes := by
  have he : G.fourCubes = G.fourChart '' Set.Icc 0 1 := by
    apply Set.Subset.antisymm
    · intro q h
      obtain ⟨x,hx,rfl⟩ := G.fourChart_surj h
      have hb := (cell_mem _).mp hx
      exact ⟨x,⟨fun i => (hb i).1,fun i => (hb i).2.le⟩,rfl⟩
    · rintro _ ⟨x,_,rfl⟩
      exact G.fourChart_mem x
  rw [he]
  exact isCompact_Icc.image G.continuous_fourChart

def haarFour : Measure (Vertex 4 → G.Space) :=
  (cellMeasure (Sampling.dim G 4)).map G.fourChart

lemma fourChart_preserving :
    MeasurePreserving G.fourChart (cellMeasure (Sampling.dim G 4)) G.haarFour :=
  ⟨G.continuous_fourChart.measurable,rfl⟩

instance haarFour_prob : IsProbabilityMeasure G.haarFour where
  measure_univ := by
    rw [haarFour,Measure.map_apply G.continuous_fourChart.measurable MeasurableSet.univ,
      Set.preimage_univ,measure_univ]

theorem ae_fourCubes : ∀ᵐ q ∂G.haarFour, q ∈ G.fourCubes := by
  apply (ae_map_iff G.continuous_fourChart.measurable.aemeasurable
    G.compact_fourCubes.measurableSet).mpr
  exact Filter.Eventually.of_forall G.fourChart_mem

#print axioms haar_prob
#print axioms compact_fourCubes
#print axioms haarFour_prob
#print axioms ae_fourCubes
end Model
end Cyclic.Coord
