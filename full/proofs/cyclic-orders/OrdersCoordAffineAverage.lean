import OrdersCoordAffineShift

/-! Uniqueness of the probability law from its successive invariance
properties. Average a bounded measurable test over the current layer.
The result ignores one additional layer, reducing to the constant test. -/
noncomputable section
namespace Cyclic.Orders.Nil.Model.Sample
open MeasureTheory Filter
open Cyclic.Sharp (Torus)
open scoped Classical
set_option autoImplicit false
variable {d k n m : ℕ} (G : Model d)

def layerAct (k : ℕ) (p : Domain d) :=
  act G (mask G k (rep p.1)) (mask G k (rep p.2))

def layerAvg (k : ℕ) (F : Points G → ℝ) (q : Points G) :=
  ∫ p, F (layerAct G k p q) ∂uniform d

lemma mask_meas (k : ℕ) : Measurable (mask G k) := by
  apply measurable_pi_iff.mpr
  intro i
  by_cases hi : G.w i < k
  · simp only [mask,if_pos hi]
    exact measurable_const
  simp only [mask,if_neg hi]
  exact measurable_pi_apply _

lemma layerAct_meas (k : ℕ) : Measurable (Function.uncurry (layerAct G k)) := by
  have hu := (mask_meas G k).comp (Sharp.Ext.measurable_rep d)
  exact (G.continuous_action.measurable.comp
    (f := fun p : Domain d × Points G => (mask G k (rep p.1.1),p.2.1))
    ((hu.comp measurable_fst.fst).prodMk measurable_snd.fst)).prodMk
    (G.continuous_action.measurable.comp
    (f := fun p : Domain d × Points G => (mask G k (rep p.1.2),p.2.2))
    ((hu.comp measurable_fst.snd).prodMk measurable_snd.snd))

variable {F : Points G → ℝ}

lemma layerAvg_meas (k : ℕ) (hf : Measurable F) : Measurable (layerAvg G k F) := by
  have h : Measurable (fun z : Points G × Domain d => F (layerAct G k z.2 z.1)) :=
    hf.comp ((layerAct_meas G k).comp (f := fun p : Points G × Domain d => (p.2,p.1)) (measurable_snd.prodMk measurable_fst))
  exact (h.stronglyMeasurable.integral_prod_right' (ν := uniform d)).measurable

lemma layerAvg_bound (k : ℕ) (hb : ∀ z, ‖F z‖ ≤ 1) (q : Points G) :
    ‖layerAvg G k F q‖ ≤ 1 := by
  apply le_trans (norm_integral_le_of_norm_le_const (C := 1) ?_)
  · simp
  exact Eventually.of_forall fun _ => hb _

theorem layerAvg_ignores (hf : Measurable F) (hh : Ignores G (k+1) F) :
    Ignores G k (layerAvg G k F) := by
  intro x y u v hx hy
  let f := fun p => F (layerAct G k p (G.project x,G.project y))
  have hm : Measurable f :=
    hf.comp ((layerAct_meas G k).comp
      (f := fun p => (p,G.project x,G.project y)) (measurable_id.prodMk measurable_const))
  change (∫ p, f p ∂uniform d) = _
  rw [← integral_preserving (move_preserving (u-x) (v-y)) hm.stronglyMeasurable]
  unfold layerAvg
  apply integral_congr_ae
  refine Eventually.of_forall fun p => ?_
  simp only [f,layerAct,act,move,leftAction_project]
  exact test_eq G hh (mask_move G hx p.1) (mask_move G hy p.2)

variable {μ ν : Measure (Points G)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

lemma integral_layerAvg (hμ : InvariantLayers G μ)
    (hf : Measurable F) (hb : ∀ z, ‖F z‖ ≤ 1) (hh : Ignores G (k+1) F) :
    (∫ q, layerAvg G k F q ∂μ) = ∫ q, F q ∂μ := by
  have hI : Integrable (Function.uncurry fun q p => F (layerAct G k p q))
      (μ.prod (uniform d)) := by
    apply Integrable.of_bound
      (hf.comp ((layerAct_meas G k).comp (f := fun p : Points G × Domain d => (p.2,p.1)) (measurable_snd.prodMk measurable_fst))).aestronglyMeasurable 1
    exact Eventually.of_forall fun _ => hb _
  have he (p : Domain d) : (∫ q, F (layerAct G k p q) ∂μ) = ∫ q, F q ∂μ :=
    hμ k F hf hh _ _ (mask_level G _) (mask_level G _)
  unfold layerAvg
  rw [integral_integral_swap hI]
  simp only [he]
  simp

theorem integral_eq (hμ : InvariantLayers G μ) (hν : InvariantLayers G ν)
    (hf : Measurable F) (hb : ∀ z, ‖F z‖ ≤ 1) (hh : Ignores G k F) :
    (∫ q, F q ∂μ) = ∫ q, F q ∂ν := by
  induction k generalizing F with
  | zero =>
    have he : F = fun _ => F (G.project 0,G.project 0) := by
      funext q
      obtain ⟨x,y⟩ := q
      obtain ⟨u,rfl⟩ := G.project_surjective x
      obtain ⟨v,rfl⟩ := G.project_surjective y
      exact hh u v 0 0 (fun _ h => by omega) (fun _ h => by omega)
    rw [he]
    simp
  | succ k ih =>
    rw [← integral_layerAvg G hμ hf hb hh,← integral_layerAvg G hν hf hb hh]
    exact ih (layerAvg_meas G k hf) (layerAvg_bound G k hb) (layerAvg_ignores G hf hh)

theorem unique_law (hμ : InvariantLayers G μ) (hν : InvariantLayers G ν) : μ = ν := by
  apply Measure.ext
  intro S hS
  let f : Points G → ℝ := S.indicator 1
  have hm : Measurable f := measurable_const.indicator hS
  have hb : ∀ z, ‖f z‖ ≤ 1 := by
    intro z
    by_cases hz : z ∈ S <;> simp [f,hz]
  have hh : Ignores G (G.step+1) f := by
    intro x y u v hx hy
    have he : x = u := funext fun i => hx i (Nat.lt_succ_of_le (G.degree i))
    have he' : y = v := funext fun i => hy i (Nat.lt_succ_of_le (G.degree i))
    rw [he,he']
  have he := integral_eq G hμ hν hm hb hh
  unfold f at he
  rw [integral_indicator_one hS,integral_indicator_one hS] at he
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ S) (measure_ne_top ν S)).mp he

theorem law_eq (hne : n ≠ m) (x y : G.Space) : law G n m x y = G.haar.prod G.haar :=
  unique_law G (sample_invariant G hne x y) (product_invariant G)

#print axioms layerAvg_ignores
#print axioms unique_law
#print axioms law_eq
end Cyclic.Orders.Nil.Model.Sample
