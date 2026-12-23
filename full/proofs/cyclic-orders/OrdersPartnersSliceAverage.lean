import OrdersPartnersSliceBoolean
import OrdersNetworkHaarCubes
import Mathlib.MeasureTheory.Integral.Average

noncomputable section
namespace Cyclic.Orders.Nil.Slice
open Finset MeasureTheory Filter Topology Sharp.Vertical
open Sharp (Torus Ext Z)
open scoped Classical BigOperators ComplexConjugate ENNReal
set_option autoImplicit false

variable {d a k m r : ℕ} {G : Model d} {N U : Submodule ℚ (VecQ d)}

namespace Translate

abbrev T (a m : ℕ) := (Fin a → Torus m) × Torus m

def sample (t : T a m) (w : Vertex a) :=
  affine (Ext.rep t.2) (fun j => Ext.rep (t.1 j)) w

def signed (G : Model d) (a : ℕ) (f : G.Readout) (c : Vertex a → G.Space) :=
  G.productAt (fun _ => f) c

def test (G : Model d) (a : ℕ) (f : G.Readout) (L : Vec m →ₗ[ℝ] Vec d)
    (c : Vertex a → G.Space) (t : T a m) :=
  signed G a f (fun w => G.leftAction (G.exp (L (sample t w))) (c w))

variable (G a) (f : G.Readout) (L : Vec m →ₗ[ℝ] Vec d)

lemma continuous_signed : Continuous (signed G a f) := by
  unfold signed Model.productAt
  apply continuous_finsetProd
  intro w _
  unfold Gowers.twist
  split
  · exact f.continuous.comp (continuous_apply w)
  · exact Complex.continuous_conj.comp (f.continuous.comp (continuous_apply w))

lemma sample_meas (w : Vertex a) : Measurable (fun t : T a m => sample t w) :=
  ((Ext.measurable_rep m).comp measurable_snd).add (measurable_sum _ fun j _ =>
    (Ext.measurable_rep m).comp ((measurable_pi_apply j).comp measurable_fst))

lemma test_meas : Measurable (Function.uncurry (test G a f L)) := by
  refine (continuous_signed a G f).measurable.comp
    (f := fun z : (Vertex a → G.Space) × T a m =>
      fun w => G.leftAction (G.exp (L (sample z.2 w))) (z.1 w)) ?_
  refine measurable_pi_lambda _ fun w => G.continuous_action.measurable.comp
    (f := fun z : (Vertex a → G.Space) × T a m => (G.exp (L (sample z.2 w)),z.1 w)) ?_
  exact (G.smooth_exp.continuous.measurable.comp
    (L.continuous_of_finiteDimensional.measurable.comp ((sample_meas a w).comp measurable_snd))).prodMk
    ((measurable_pi_apply w).comp measurable_fst)

lemma test_bounded : ∃ R : ℝ, ∀ c t, ‖test G a f L c t‖ ≤ R := by
  obtain ⟨R,hR⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_signed a G f).continuousOn
  exact ⟨R,fun _ _ => hR _ (Set.mem_univ _)⟩

abbrev law (a m : ℕ) := (Toral.law (Sharp.haar m) a).prod (Sharp.haar m)

lemma test_int : Integrable (Function.uncurry (test G a f L))
    ((G.haarCubes a).prod (law a m)) := by
  obtain ⟨R,hR⟩ := test_bounded a G f L
  exact Integrable.of_bound (test_meas a G f L).aestronglyMeasurable R
    (ae_of_all _ fun z => hR z.1 z.2)

lemma test_int_at (c : Vertex a → G.Space) : Integrable (test G a f L c) (law a m) := by
  obtain ⟨R,hR⟩ := test_bounded a G f L
  exact Integrable.of_bound (test_meas a G f L).of_uncurry_left.aestronglyMeasurable R
    (ae_of_all _ (hR c))

lemma invariant (t : T a m) :
    (∫ c, test G a f L c t ∂G.haarCubes a) = G.meanCube a f := by
  have hp := G.haarCubes_invariant a (affine_cube G L (Ext.rep t.2) (fun j => Ext.rep (t.1 j)))
  have hi := integral_map (μ := G.haarCubes a) hp.measurable.aemeasurable
    (continuous_signed a G f).aestronglyMeasurable
  rw [hp.map_eq] at hi
  exact hi.symm

/-- Average the translates of an entire cube simultaneously, then
freeze the original cube. This uses invariance only on the left. -/
theorem select_cube :
    ∃ q : Vertex a → Vec d, G.Cube q ∧
      ‖G.meanCube a f‖ ≤ ‖mix a (fun w t => f (G.project (G.mul (G.exp (L t)) (q w))))‖ := by
  have hi := test_int a G f L
  have he : (∫ c, ∫ t, test G a f L c t ∂law a m ∂G.haarCubes a) = G.meanCube a f := by
    rw [integral_integral_swap (f := test G a f L) hi]
    simp only [invariant]
    simp
  have hz : G.haarCubes a (G.cubes a)ᶜ = 0 := G.ae_cubes a
  obtain ⟨c,hc,hc'⟩ := exists_notMem_null_integral_le hi.integral_prod_left.norm hz
  obtain ⟨q,hq,hc⟩ := (show c ∈ G.cubes a from not_not.mp hc)
  refine ⟨q,hq,?_⟩
  have hm := (norm_integral_le_integral_norm _).trans hc'
  change ‖∫ c, ∫ t, test G a f L c t ∂law a m ∂G.haarCubes a‖ ≤
    ‖∫ t, test G a f L c t ∂law a m‖ at hm
  rw [he,integral_prod _ (test_int_at a G f L c)] at hm
  rw [mix_eq]
  have hc' : c = (fun v => G.project (q v)) := (funext hc).symm
  rw [hc'] at hm
  exact hm

#print axioms select_cube
end Translate

end Cyclic.Orders.Nil.Slice
end
