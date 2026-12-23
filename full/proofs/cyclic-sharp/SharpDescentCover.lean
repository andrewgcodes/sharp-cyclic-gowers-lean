import SharpDescentCoverIntegral
import SharpCoordModeSelect

/-!
# The selected vertical Fourier integral on the extension

The constant phase on a pair of three-faces has the form required by
reflection. The coefficient has square and 16/5-power masses at most one,
and the entire real-cover calculation is absolutely integrable.
-/
noncomputable section
namespace Cyclic.Sharp.Vertical
open MeasureTheory Coord Finset
set_option autoImplicit false

variable {d : ℕ} (G : Model d) {f : G.Space → ℂ}

lemma cellMode_unit (hb : ∀ x, ‖f x‖ ≤ 1) (χ : Z (count G 3))
    (x : Extension G χ) : ‖cellMode G f χ x‖ ≤ 1 :=
  mode_bound G hb _ _ _

lemma row_parseval (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1)
    (χ : Z (count G 3)) (a : Horiz G) :
    HasSum (fun l => ‖mode G f a l χ‖^2)
      (∫ x, ‖topMode G f a χ x‖^2 ∂haar (count G 2)) := by
  have hpair : Measurable (fun x : Torus (count G 2) => (a,x)) :=
    measurable_const.prodMk measurable_id
  have hp := (topMode_measurable G hf χ).comp hpair
  simp only [Function.comp_def] at hp
  have hm : Measurable (topMode G f a χ) := hp
  exact torus_parseval (f := topMode G f a χ) (Assembly.mem_square hm (topMode_bound G hb a χ))

theorem cellMode_integrable (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1) (χ : Z (count G 3)) :
    Integrable (Star.square (cellMode G f χ)) (Ext.μ (M G χ)) := by
  let g := fun p : Torus (count G 1) × Z (count G 2) => ‖mode G f (Ext.rep p.1) p.2 χ‖^2
  have hm : Measurable g := ((cellMode_measurable G hf χ).norm.pow_const 2).comp
    (Ext.measurePreserving_mk (M G χ)).measurable
  have hi (a : Torus (count G 1)) :
      Integrable (fun l => g (a,l)) Measure.count :=
    integrable_count_iff.mpr (row_parseval G hf hb χ (Ext.rep a)).summable.norm
  have he (a : Torus (count G 1)) :
      (∫ l, ‖g (a,l)‖ ∂Measure.count) ≤ 1 := by
    have h : (∫ l, ‖g (a,l)‖ ∂Measure.count) =
        ∑' l, ‖mode G f (Ext.rep a) l χ‖^2 := by
      rw [integral_countable (hi a).norm]
      simp [g,Measure.real_def]
    rw [h,(row_parseval G hf hb χ (Ext.rep a)).tsum_eq]
    exact square_bound (topMode_bound G hb _ _)
  change Integrable g ((haar (count G 1)).prod Measure.count)
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  refine ⟨Filter.Eventually.of_forall hi,?_⟩
  apply Integrable.of_bound (hm.norm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable 1
  apply Filter.Eventually.of_forall
  intro a
  rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  exact he a

theorem cellMode_mass (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1) (χ : Z (count G 3)) :
    (∫ x, Star.square (cellMode G f χ) x ∂Ext.μ (M G χ)) = topMass G f χ := by
  rw [Ext.integral_sum _ (cellMode_integrable G hf hb χ),topMass]
  exact integral_congr_ae (Filter.Eventually.of_forall fun a =>
    (row_parseval G hf hb χ (Ext.rep a)).tsum_eq)

theorem cellMode_square (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1) (χ : Z (count G 3)) :
    Star.Base (Ext.μ (M G χ)) (Star.square (cellMode G f χ)) := by
  refine ⟨(cellMode_measurable G hf χ).norm.pow_const 2,fun _ => sq_nonneg _,
    cellMode_integrable G hf hb χ,?_⟩
  rw [cellMode_mass G hf hb χ,topMass]
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall
    fun _ => integral_nonneg (fun _ => sq_nonneg _)) (integrable_const (1:ℝ))
    (Filter.Eventually.of_forall fun a => square_bound (topMode_bound G hb (Ext.rep a) χ))).trans ?_
  simp

theorem cellMode_power (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1) (χ : Z (count G 3)) :
    Star.Base (Ext.μ (M G χ)) (Star.power (cellMode G f χ)) :=
  Star.base_power (cellMode_measurable G hf χ) (cellMode_unit G hb χ) (cellMode_square G hf hb χ)

theorem cover_selection (f : Regular.Readout G) (hb : ∀ x, ‖f x‖ ≤ 1)
    {n : ℕ} (hn : 2 ≤ n) (h : eps n ≤ ‖Regular.fourth G f‖) :
    ∃ χ, eps (3*n) ≤ ‖Reflect.mixed (Ext.μ (M G χ)) (coverPhase G χ)
      (Reflect.same (cellMode G f χ))‖ := by
  obtain ⟨χ,hχ⟩ := top_selection G f hb hn h
  exact ⟨χ,hχ.trans_eq (congrArg norm (topIntegral_mixed G f.continuous.measurable hb χ))⟩

#print axioms cellMode_mass
#print axioms cellMode_square
#print axioms cellMode_power
#print axioms cover_selection

end Cyclic.Sharp.Vertical
