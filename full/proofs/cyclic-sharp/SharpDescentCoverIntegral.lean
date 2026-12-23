import SharpDescentCoverZip
import SharpDescentCoverFace

/-! Identification of the absolutely convergent frequency expansion
with the Haar integral on five copies of the extension. -/
noncomputable section
namespace Cyclic.Sharp.Vertical
open MeasureTheory Coord Finset
open Cyclic.Sharp.Star (Param law)
set_option autoImplicit false

variable {d : ℕ} (G : Model d) {f : G.Space → ℂ}

lemma topMode_measurable (hf : Measurable f) (χ : Z (count G 3)) :
    Measurable (fun u : Horiz G × Torus (count G 2) => topMode G f u.1 χ u.2) := by
  let h := fun (u : Horiz G × Torus (count G 2)) z => f (Q G u.1 u.2 z)
  have he : Measurable (fun p : (Horiz G × Torus (count G 2)) × Torus (count G 3) =>
      h p.1 p.2) :=
    hf.comp ((continuous_Q G).measurable.comp
      (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)))
  exact coeff_measurable (g := h) he χ

lemma rawMode_measurable (hf : Measurable f) (χ : Z (count G 3)) :
    Measurable (rawMode G f χ) := by
  apply measurable_from_prod_countable_left
  intro l
  exact coeff_measurable (g := fun a => topMode G f a χ) (topMode_measurable G hf χ) l

lemma cellMode_measurable (hf : Measurable f) (χ : Z (count G 3)) :
    Measurable (cellMode G f χ) :=
  (rawMode_measurable G hf χ).comp (Ext.measurable_sectionRep (M G χ))

lemma coverCube_measurable (hf : Measurable f) (χ : Z (count G 3)) :
    Measurable (coverCube G f χ) := by
  have he : coverCube G f χ =
      Reflect.integrand (coverPhase G χ) (Reflect.same (cellMode G f χ)) :=
    funext (coverCube_eq G χ f)
  rw [he]
  apply (coverPhase_valid G χ).meas.mul
  exact weight_measurable (g := fun z w => cellMode G f χ (Reflect.vertex z w))
    (fun w => (cellMode_measurable G hf χ).comp (Reflect.measurable_vertex w))

lemma merged_vertex (χ : Z (count G 3)) (p : FreqArgs G) (a : BaseArgs G) (w : Vtx) :
    let z := Cells.merge (M G χ) (p,a)
    Gowers.vertex (fun i => Ext.sectionRep (Reflect.dirs z i)) (Ext.sectionRep z.1) w =
      (realMask a w,Gowers.vertex p.1 p.2 w) := by
  dsimp only
  simp only [Gowers.vertex,Cells.merge_dir,Cells.merge_base,Ext.sectionRep,Ext.mk_base,
    Ext.mk_label,Cells.split_realMask]
  apply Prod.ext
  · simp only [Prod.fst_add,Prod.fst_sum]
  · simp only [Prod.snd_add,Prod.snd_sum]

lemma coverCube_merge (f : G.Space → ℂ) (χ : Z (count G 3)) (p : FreqArgs G) (a : BaseArgs G) :
    coverCube G f χ (Cells.merge (M G χ) (p,a)) = affineProduct G f χ p a := by
  unfold coverCube Gowers.cube affineProduct weight
  apply prod_congr rfl
  intro w _
  rw [merged_vertex]
  rfl

lemma merged_integrable (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1) (χ : Z (count G 3)) :
    Integrable (fun u : FreqArgs G × BaseArgs G => affineProduct G f χ u.1 u.2)
      (Measure.count.prod (maskMeasure 1 (count G 1))) := by
  have he : (fun u : FreqArgs G × BaseArgs G => affineProduct G f χ u.1 u.2) =
      coverCube G f χ ∘ Cells.merge (M G χ) :=
    funext fun u => (coverCube_merge G f χ u.1 u.2).symm
  have hm : Measurable (fun u : FreqArgs G × BaseArgs G => affineProduct G f χ u.1 u.2) :=
    he ▸ ((coverCube_measurable G hf χ).comp (Cells.merge_preserving (M G χ)).measurable)
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  refine ⟨Filter.Eventually.of_forall (affineProduct_integrable G hf hb χ),?_⟩
  exact integrable_count_iff.mpr (topIntegral_abs G hf hb χ).norm

theorem coverCube_integrable (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1) (χ : Z (count G 3)) :
    Integrable (coverCube G f χ) (law (Ext.μ (M G χ))) := by
  apply ((Cells.merge_preserving (M G χ)).integrable_comp
    (coverCube_measurable G hf χ).aestronglyMeasurable).mp
  have he : coverCube G f χ ∘ Cells.merge (M G χ) =
      fun u : FreqArgs G × BaseArgs G => affineProduct G f χ u.1 u.2 :=
    funext fun u => coverCube_merge G f χ u.1 u.2
  rw [he]
  exact merged_integrable G hf hb χ

theorem topIntegral_cover (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1) (χ : Z (count G 3)) :
    topIntegral G f χ = ∫ z, coverCube G f χ z ∂law (Ext.μ (M G χ)) := by
  have hp := Cells.merge_preserving (M G χ)
  have hi := merged_integrable G hf hb χ
  have he : (∫ z, coverCube G f χ z ∂law (Ext.μ (M G χ))) =
      ∫ u : FreqArgs G × BaseArgs G, affineProduct G f χ u.1 u.2
        ∂(Measure.count.prod (maskMeasure 1 (count G 1))) := by
    rw [← hp.map_eq,integral_map hp.measurable.aemeasurable
      (coverCube_measurable G hf χ).aestronglyMeasurable]
    exact integral_congr_ae (Filter.Eventually.of_forall fun u => coverCube_merge G f χ u.1 u.2)
  rw [he,integral_prod _ hi,integral_countable hi.integral_prod_left]
  simpa only [Measure.real_def,Measure.count_singleton,ENNReal.toReal_one,one_smul] using
    (topIntegral_sum G hf hb χ).tsum_eq.symm

theorem topIntegral_mixed (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1) (χ : Z (count G 3)) :
    topIntegral G f χ = Reflect.mixed (Ext.μ (M G χ)) (coverPhase G χ)
      (Reflect.same (cellMode G f χ)) := by
  rw [topIntegral_cover G hf hb χ]
  exact integral_congr_ae (Filter.Eventually.of_forall (coverCube_eq G χ f))

#print axioms coverCube_integrable
#print axioms topIntegral_cover
#print axioms topIntegral_mixed

end Cyclic.Sharp.Vertical
