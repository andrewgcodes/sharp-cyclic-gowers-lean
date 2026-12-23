import OrdersDescentResidual
import OrdersDescentHybrid
import OrdersDenomTruncate

/-! Independent shifts at a single vertex remove any surplus top layer.
This lets the pair disintegration recurse without any Fourier summation. -/
noncomputable section
namespace Cyclic.Orders.Nil.Model
open MeasureTheory UnitAddTorus Finset
open Sharp (Torus haar coeff_integral)
open scoped Classical ComplexConjugate
set_option autoImplicit false
variable {d j k : ℕ} (G : Model d)
attribute [local instance] Central.cubeBorel

theorem mixed_translate {F : Vertex j → G.Space → ℂ} (hF : ∀ w, Continuous (F w))
    {c : Vertex j → Vec d} (hc : G.Cube c) :
    G.mixed j (fun w x => F w (G.leftAction (c w) x)) = G.mixed j F := by
  have hp := G.haarCubes_invariant j hc
  have h := (integral_map (μ := G.haarCubes j) hp.measurable.aemeasurable
    (G.productAt_continuous hF).aestronglyMeasurable).symm
  rw [hp.map_eq] at h
  exact h

theorem meanCube_top_vanish (hj : j ≤ G.step) (F : G.Readout)
    (hF : G.topAction.mode F 0 = 0) : G.meanCube j F = 0 := by
  let P (q : Vertex j → G.Space) :=
    ∏ w ∈ univ.erase (∅ : Vertex j), Gowers.twist w.card (F (q w))
  have hp : Continuous P := by
    apply continuous_finsetProd
    intro w _
    unfold Gowers.twist
    split
    · exact F.continuous.comp (continuous_apply w)
    exact Complex.continuous_conj.comp (F.continuous.comp (continuous_apply w))
  let R (z : Torus d) (q : Vertex j → G.Space) := F (G.topAction.act z (q ∅)) * P q
  have hR : Continuous (Function.uncurry R) :=
    (F.continuous.comp (G.topAction.continuous_act continuous_fst
       ((continuous_apply (∅ : Vertex j)).comp continuous_snd))).mul (hp.comp continuous_snd)
  have hi : Integrable (Function.uncurry R) ((Sharp.haar d).prod (G.haarCubes j)) :=
    hR.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hz (z : Torus d) : (∫ q, R z q ∂G.haarCubes j) = G.meanCube j F := by
    obtain ⟨x,hx,he⟩ := G.top_realized z
    have hc := Cube.basic (∅ : Vertex j) univ (by simp) (G.level_mono
      (show (∅ : Vertex j).card + (univ : Vertex j).card ≤ G.step by simpa using hj) hx)
    rw [meanCube,← G.mixed_translate (fun _ => F.continuous) hc,mixed]
    apply integral_congr_ae
    filter_upwards with q
    rw [productAt,← mul_prod_erase _ _ (mem_univ (∅ : Vertex j))]
    unfold R P
    congr 1
    · simp [face,he,Gowers.twist]
    refine prod_congr rfl fun w hw => ?_
    have hw' := (mem_erase.mp hw).1
    have hn : ¬Disjoint (univ : Vertex j) w := by
      obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr hw'
      exact fun hd => disjoint_left.mp hd (mem_univ i) hi
    simp [face,hn]
  have hq (q : Vertex j → G.Space) : (∫ z, R z q ∂Sharp.haar d) = 0 := by
    have he : G.topAction.mode F 0 (q ∅) = 0 := by rw [hF]; rfl
    simp [Central.mode_apply,coeff_integral,mFourier_zero] at he
    simp [R,integral_mul_const,he]
  have he := integral_integral_swap hi
  simpa only [hz,hq,integral_const,probReal_univ,one_smul] using he

theorem top_average_mean (hj : j ≤ G.step) (f : G.Readout) (hf : ∀ x, ‖f x‖ ≤ 1) :
    G.meanCube j f = G.meanCube j (G.topAction.mode f 0) := by
  let g := G.topAction.mode f 0
  have hi (z x) : g (G.topAction.act z x) = g x := by
    simp [g,Central.mode_act,mFourier_zero]
  have hz : G.topAction.mode (f-g) 0 = 0 := by
    apply ContinuousMap.ext
    intro x
    have hc : Integrable (fun z => f (G.topAction.act z x)) (Sharp.haar d) :=
      (f.continuous.comp (G.topAction.continuous_act continuous_id continuous_const)
        ).integrable_of_hasCompactSupport (.of_compactSpace _)
    have he : (∫ z, f (G.topAction.act z x) ∂Sharp.haar d) = g x := by
      simp [g,Central.mode_apply,coeff_integral,mFourier_zero]
    simp [Central.mode_apply,coeff_integral,mFourier_zero,hi,
      integral_sub hc (integrable_const (g x)),he]
  have hh := G.mixed_replace j (fun _ => f) (fun _ => g) (fun _ => f.continuous)
    (fun _ => g.continuous) (fun _ => hf) (fun _ => G.topAction.mode_bound f hf _)
    (le_refl (0:ℝ)) (fun _ => by
      change ‖G.meanCube j (f-g : G.Readout)‖ ≤ _
      rw [G.meanCube_top_vanish hj _ hz,norm_zero]; positivity)
  simp [sub_eq_zero] at hh
  exact hh

#print axioms top_average_mean
end Cyclic.Orders.Nil.Model
end
