import OrdersNetworkFlatCapture
import OrdersDescentMode
import OrdersGowersHaarProduct

/-! Affine torus translations are projections of genuine cubes in the
original group. Thus adding the torus as an independent factor leaves
the entire cube integral unchanged, even at order zero. -/

noncomputable section
namespace Cyclic.Orders.Nil.Frame
open MeasureTheory Module UnitAddTorus Finset
open Cyclic.Sharp (Z Torus Primitive Ext haar steps rationalMass)
open Cyclic.Sharp.Vertical (extendQ)
open scoped Classical BigOperators ComplexConjugate Matrix
set_option autoImplicit false
variable {d r t a R : ℕ} {G : Model d} {N : Submodule ℚ (VecQ d)} {δ : ℝ}
variable (A : Frame G N r)

lemma affine_admissible (h : Fin a → Torus r) (z : Torus r) :
    A.action.Admissible (affine z h) := by
  have hconst : A.action.Admissible (fun _ : Vertex a => z) := by
    obtain ⟨x,_,he⟩ := A.act_left z
    exact ⟨_,Model.Cube.const G x,fun _ _ => congrFun he _⟩
  have hstep (i : Fin a) : A.action.Admissible
      (fun w : Vertex a => if i ∈ w then h i else 0) := by
    obtain ⟨x,_,he⟩ := A.act_left (h i)
    refine ⟨_,Model.Cube.basic {i} ∅ (by simp)
      (by simpa using G.level_one x),?_⟩
    intro w y
    by_cases hi : i ∈ w
    · simp [hi,he,Model.face]
    simp [hi,Model.face,A.action.zero]
  have hs := A.action.sum_admissible (fun i w => if i ∈ w then h i else 0) hstep
  simp only [sum_ite_mem,univ_inter] at hs
  exact A.action.add_admissible hconst hs

theorem affine_preserving (h : Fin a → Torus r) (z : Torus r) :
    MeasurePreserving (fun (q : Vertex a → G.Space) w => A.action.act (affine z h w) (q w))
      (G.haarCubes a) (G.haarCubes a) := by
  obtain ⟨c,hc,he⟩ := A.affine_admissible h z
  simp_rw [he]
  exact G.haarCubes_invariant a hc

theorem affine_mean (F : G.Readout) (h : Fin a → Torus r) (z : Torus r) :
    (∫ q, ∏ w : Vertex a, Gowers.twist w.card (F (A.action.act (affine z h w) (q w)))
      ∂G.haarCubes a) = G.meanCube a F := by
  have hm := A.affine_preserving h z
  have hc := G.productAt_continuous (a := a) (F := fun _ => ⇑F) (fun _ => F.continuous)
  exact (integral_map hm.measurable.aemeasurable hc.aestronglyMeasurable).symm.trans
    (by rw [hm.map_eq];rfl)

theorem meanCube_flat (a : ℕ) (F : G.Readout) :
    G.meanCube a F =
      ∫ h, ∫ z, ∫ q, ∏ w : Vertex a, Gowers.twist w.card (F (A.action.act (affine z h w) (q w)))
        ∂G.haarCubes a ∂haar r ∂steps a r := by
  simp only [A.affine_mean F,integral_const,probReal_univ,one_smul]

def flatProduct (a : ℕ) (F : G.Readout) (q : Vertex a → G.Space) (h : Fin a → Torus r)
    (z : Torus r) :=
  ∏ w : Vertex a, Gowers.twist w.card (F (A.action.act (affine z h w) (q w)))

lemma flatProduct_continuous (a : ℕ) (F : G.Readout) :
    Continuous (fun p : (Vertex a → G.Space) × ((Fin a → Torus r) × Torus r) =>
      A.flatProduct a F p.1 p.2.1 p.2.2) := by
  apply continuous_finsetProd
  intro w _
  have h : Continuous (fun p : (Vertex a → G.Space) × ((Fin a → Torus r) × Torus r) =>
      F (A.action.act (affine p.2.2 p.2.1 w) (p.1 w))) :=
    F.continuous.comp (A.action.continuous_act
      (continuous_snd.snd.add (continuous_finsetSum _ fun j _ =>
        (continuous_apply j).comp continuous_snd.fst)) ((continuous_apply w).comp continuous_fst))
  unfold Gowers.twist
  split
  · exact h
  · exact Complex.continuous_conj.comp h

def flatTest (a : ℕ) (F : G.Readout) (q : Vertex a → G.Space) :=
  ∫ h, ∫ z, A.flatProduct a F q h z ∂haar r ∂steps a r

theorem flatTest_continuous (a : ℕ) (F : G.Readout) : Continuous (A.flatTest a F) := by
  have h := A.flatProduct_continuous a F
  have hf (q) : Integrable (fun p => A.flatProduct a F q p.1 p.2)
      ((steps a r).prod (haar r)) :=
    (h.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have he : A.flatTest a F = fun q => ∫ p, A.flatProduct a F q p.1 p.2
      ∂(steps a r).prod (haar r) := funext fun q => (integral_prod _ (hf q)).symm
  rw [he]
  simpa only [Measure.restrict_univ] using!
    continuous_parametric_integral_of_continuous (μ := (steps a r).prod (haar r)) h isCompact_univ

theorem meanCube_flat_outer (a : ℕ) (F : G.Readout) :
    G.meanCube a F = ∫ q, A.flatTest a F q ∂G.haarCubes a := by
  let μ := (steps a r).prod (haar r)
  let P := fun q (p : (Fin a → Torus r) × Torus r) => A.flatProduct a F q p.1 p.2
  have hp : Continuous (Function.uncurry P) := A.flatProduct_continuous a F
  let _ : BorelSpace (Torus r) := inferInstance
  let _ : BorelSpace (Fin a → Torus r) := inferInstance
  let _ : BorelSpace ((Fin a → Torus r) × Torus r) := inferInstance
  let _ : BorelSpace (Vertex a → G.Space) := inferInstance
  let _ : SecondCountableTopology ((Fin a → Torus r) × Torus r) := inferInstance
  have hi : Integrable (Function.uncurry P) ((G.haarCubes a).prod μ) :=
    hp.integrable_of_hasCompactSupport (.of_compactSpace _)
  have he (q) : A.flatTest a F q = ∫ p, P q p ∂μ :=
    (integral_prod (P q)
      ((hp.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
        (.of_compactSpace _))).symm
  simp_rw [he]
  rw [integral_integral_swap hi]
  have hconst (p) : (∫ q, P q p ∂G.haarCubes a) = G.meanCube a F :=
    A.affine_mean F p.1 p.2
  simp only [hconst,integral_const,probReal_univ,one_smul]

#print axioms flatTest_continuous
#print axioms meanCube_flat_outer
#print axioms affine_preserving
#print axioms meanCube_flat
#print axioms capture_mass
end Cyclic.Orders.Nil.Frame
end
