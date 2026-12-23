import SharpCoordHaarIndex
import SharpDenomVerticalQ

/-!
# Independent horizontal and vertical parameters for Haar four-cubes
The input domain is a product of tori. At a vertex the horizontal lift
is the sum of the chosen real representatives, never folded back to the
unit cell. Only the two vertical blocks may be evaluated modulo one.
-/
noncomputable section
namespace Cyclic.Sharp.Vertical
open MeasureTheory Coord
set_option autoImplicit false
variable {d : ℕ} (G : Model d)

abbrev BlockPoint := Torus (count G 1) × Torus (count G 2) × Torus (count G 3)
abbrev BlockFour := Mask 1 (count G 1) × Mask 2 (count G 2) × Mask 3 (count G 3)

def pointChart (p : BlockPoint G) : G.Space := Q G (Ext.rep p.1) p.2.1 p.2.2
def cubeChart (p : BlockFour G) (w : Vtx) : G.Space :=
  Q G (realMask p.1 w) (mask p.2.1 w) (mask p.2.2 w)

lemma cubeChart_eq (p : BlockFour G) (w : Vtx) :
    cubeChart G p w =
      G.project (point G (realMask p.1 w) (realMask p.2.1 w) (realMask p.2.2 w)) := by
  rw [cubeChart,← torus_realMask p.2.1,← torus_realMask p.2.2,Q_torus]

lemma pointChart_rows (x : Torus d) :
    pointChart G (row G 1 x,row G 2 x,row G 3 x) = G.project (Ext.rep x) := by
  simp only [pointChart,Q,row_rep,point_parts]

lemma cubeChart_rows (x : Torus (Sampling.dim G 4)) :
    cubeChart G (cubeRow G 1 x,cubeRow G 2 x,cubeRow G 3 x) = G.fourChart (Ext.rep x) := by
  funext w
  rw [cubeChart_eq]
  simp only [← part_decode,point_parts,Model.fourChart]

lemma measurable_point_chart : Measurable (pointChart G) := by
  have h : Continuous (fun p : Horiz G × Middle G × Top G =>
      point G p.1 p.2.1 p.2.2) := (split G).symm.toLinearMap.continuous_of_finiteDimensional
  exact G.project_continuous.measurable.comp (h.measurable.comp
    (((Ext.measurable_rep _).comp measurable_fst).prodMk
      (((Ext.measurable_rep _).comp measurable_snd.fst).prodMk
        ((Ext.measurable_rep _).comp measurable_snd.snd))))

lemma measurable_cube_chart : Measurable (cubeChart G) := by
  have h : Continuous (fun p : Horiz G × Middle G × Top G =>
      point G p.1 p.2.1 p.2.2) := (split G).symm.toLinearMap.continuous_of_finiteDimensional
  refine measurable_pi_lambda _ (fun w => ?_)
  simp only [cubeChart_eq]
  exact G.project_continuous.measurable.comp (h.measurable.comp
    (((measurable_realMask w).comp measurable_fst).prodMk
      (((measurable_realMask w).comp measurable_snd.fst).prodMk
        ((measurable_realMask w).comp measurable_snd.snd))))

theorem pointChart_preserving :
    MeasurePreserving (pointChart G)
      ((haar (count G 1)).prod ((haar (count G 2)).prod (haar (count G 3)))) G.haar :=
  Cells.factor (preserving_rows G) (G.project_preserving.comp (Ext.measurePreserving_rep _))
    (measurable_point_chart G) (pointChart_rows G)

theorem cubeChart_preserving :
    MeasurePreserving (cubeChart G)
      ((maskMeasure 1 (count G 1)).prod
        ((maskMeasure 2 (count G 2)).prod (maskMeasure 3 (count G 3)))) G.haarFour :=
  Cells.factor (preserving_cubeRows G)
    (G.fourChart_preserving.comp (Ext.measurePreserving_rep _))
    (measurable_cube_chart G) (cubeChart_rows G)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem integral_haar (F : G.Space → E) (hF : Integrable F G.haar) :
    (∫ x, F x ∂G.haar) = ∫ a, ∫ b, ∫ c, F (Q G (Ext.rep a) b c)
      ∂haar (count G 3) ∂haar (count G 2) ∂haar (count G 1) :=
  Cells.integral3 (pointChart_preserving G) F hF

theorem integral_haarFour (F : (Vtx → G.Space) → E) (hF : Integrable F G.haarFour) :
    (∫ q, F q ∂G.haarFour) = ∫ a, ∫ b, ∫ c,
      F (fun w => Q G (realMask a w) (mask b w) (mask c w))
      ∂maskMeasure 3 (count G 3) ∂maskMeasure 2 (count G 2) ∂maskMeasure 1 (count G 1) :=
  Cells.integral3 (cubeChart_preserving G) F hF

theorem integral_haar_cell (F : G.Space → E) (hF : Integrable F G.haar) :
    (∫ x, F x ∂G.haar) = ∫ a in cell (count G 1), ∫ b, ∫ c, F (Q G a b c)
      ∂haar (count G 3) ∂haar (count G 2) := by
  rw [integral_haar G F hF]
  exact Ext.integral_rep (fun a => ∫ b, ∫ c, F (Q G a b c)
    ∂haar (count G 3) ∂haar (count G 2))

#print axioms pointChart_preserving
#print axioms cubeChart_preserving
#print axioms integral_haar
#print axioms integral_haarFour
#print axioms integral_haar_cell
end Cyclic.Sharp.Vertical
