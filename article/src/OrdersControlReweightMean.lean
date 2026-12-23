import OrdersDenomTruncate
import OrdersDescentTorusAction

/-! Bounds valid after every left translation persist on passing to
the top-invariant part of a readout. No choice of representatives for
a non-normal lattice is required. -/
noncomputable section
namespace Cyclic.Orders.Nil.Model
open MeasureTheory UnitAddTorus
open Sharp (Torus Ext coeff_integral)
set_option autoImplicit false
variable {d : ℕ} (G : Model d)

lemma top_mean (μ : Measure G.Space) [IsProbabilityMeasure μ] (F : G.Readout) :
    (∫ x, G.topAction.mode F 0 x ∂μ) =
      ∫ t, ∫ x, F (G.topAction.act t x) ∂μ ∂Sharp.haar d := by
  have hc : Continuous (fun p : G.Space × Torus d => F (G.topAction.act p.2 p.1)) :=
    F.continuous.comp (G.topAction.continuous_act continuous_snd continuous_fst)
  have hi : Integrable (Function.uncurry (fun x t => F (G.topAction.act t x)))
      (μ.prod (Sharp.haar d)) := hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  simpa only [Central.mode_apply,coeff_integral,neg_zero,mFourier_zero,ContinuousMap.one_apply,one_mul] using!
    integral_integral_swap hi

lemma top_mean_haar (F : G.Readout) :
    (∫ x, G.topAction.mode F 0 x ∂G.haar) = ∫ x, F x ∂G.haar := by
  rw [G.top_mean]
  simp only [G.topAction.integral_act _ _ F.continuous,integral_const,probReal_univ,one_smul]

lemma top_mean_bound (μ : Measure G.Space) [IsProbabilityMeasure μ] (F : G.Readout)
    (z : ℂ) (δ : ℝ) (h : ∀ c, ‖(∫ x, F (G.leftAction c x) ∂μ) - z‖ ≤ δ)
    (b : Vec d) : ‖(∫ x, G.topAction.mode F 0 (G.leftAction b x) ∂μ) - z‖ ≤ δ := by
  let P : G.Readout := F.comp ⟨_,G.continuous_leftAction b⟩
  have hc : Continuous (fun p : G.Space × Torus d => P (G.topAction.act p.2 p.1)) :=
    P.continuous.comp (G.topAction.continuous_act continuous_snd continuous_fst)
  have hi : Integrable (Function.uncurry (fun x t => P (G.topAction.act t x)))
      (μ.prod (Sharp.haar d)) := hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hh (t : Torus d) :
      ‖(∫ x, P (G.topAction.act t x) ∂μ) - z‖ ≤ δ := by
    simpa only [G.action_mul] using! h (G.mul b (G.topPart (Ext.rep t)))
  simp only [G.topAction.mode_left]
  change ‖(∫ x, G.topAction.mode P 0 x ∂μ) - z‖ ≤ δ
  rw [G.top_mean]
  have ht := norm_integral_le_of_norm_le_const (μ := Sharp.haar d)
    (Filter.Eventually.of_forall hh)
  have hj : Integrable (fun t => ∫ x, P (G.topAction.act t x) ∂μ) (Sharp.haar d) := hi.integral_prod_right
  rw [integral_sub hj (integrable_const z)] at ht
  simpa using ht

lemma top_fixed (F : G.Readout) (v : Vec d) (hv : G.level G.step v) (x : G.Space) :
    G.topAction.mode F 0 (G.leftAction v x) = G.topAction.mode F 0 x := by
  rw [G.top_mode_level F 0 hv,mFourier_zero,ContinuousMap.one_apply,one_mul]

#print axioms top_mean_haar
#print axioms top_mean_bound
end Cyclic.Orders.Nil.Model
