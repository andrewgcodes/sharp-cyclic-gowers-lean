import SharpDescentFibreDefs

/-! The noncompact square is integrable. Its first factor supplies an
L¹ majorant uniformly over the two directions. -/
noncomputable section
namespace Cyclic.Sharp.Fibre
open MeasureTheory Finset
open scoped ComplexConjugate
set_option autoImplicit false

variable {d m t : ℕ} {M : Mat d m} {H : Torus t → Ext M → ℂ}

/-- Pointwise fibre estimates, including all exceptional base points. -/
structure Data (H : Torus t → Ext M → ℂ) : Prop where
  meas : Measurable (Function.uncurry H)
  sum : ∀ z a, Summable (fun l => ‖H z (Ext.mk M a l)‖)
  bound : ∀ z a, (∑' l, ‖H z (Ext.mk M a l)‖) ≤ 1

namespace Data
variable (h : Data H)
include h

lemma eval {X : Type} [MeasurableSpace X] {z : X → Torus t} {x : X → Ext M}
    (hz : Measurable z) (hx : Measurable x) : Measurable (fun i => H (z i) (x i)) :=
  h.meas.comp (hz.prodMk hx)

lemma unit (z : Torus t) (x : Ext M) : ‖H z x‖ ≤ 1 := by
  have hu := (h.sum z x.base).le_tsum x.label (fun _ _ => norm_nonneg _)
  simpa only [Ext.mk_eta] using hu.trans (h.bound z x.base)

lemma integrable (z : Torus t) : Integrable (H z) (Ext.μ M) := by
  let f := fun p : Torus d × Z m => H z (Ext.mk M p.1 p.2)
  have hm : Measurable f :=
    h.eval measurable_const (Ext.measurePreserving_mk M).measurable
  change Integrable f ((haar d).prod Measure.count)
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  have hi (a : Torus d) : Integrable (fun l => f (a,l)) Measure.count :=
    integrable_count_iff.mpr (h.sum z a)
  refine ⟨Filter.Eventually.of_forall hi,?_⟩
  apply Integrable.of_bound hm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable 1
  apply Filter.Eventually.of_forall
  intro a
  rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _)),integral_countable (hi a).norm]
  simpa [f,Measure.real_def] using h.bound z a

lemma square_bound (z : Torus t) (q : Ext M × Ext M) (x : Ext M) :
    ‖Gowers.delta q.1 (Gowers.delta q.2 (H z)) x‖ ≤ ‖H z x‖ := by
  simp only [Gowers.delta,norm_mul,Complex.norm_conj]
  apply (mul_le_of_le_one_right (by positivity) (mul_le_one₀
    (h.unit _ _) (norm_nonneg _) (h.unit _ _))).trans
  exact mul_le_of_le_one_right (norm_nonneg _) (h.unit _ _)

lemma square_meas {X : Type} [MeasurableSpace X] {z : X → Torus t} {x u v : X → Ext M}
    (hz : Measurable z) (hx : Measurable x) (hu : Measurable u) (hv : Measurable v) :
    Measurable (fun i => Gowers.delta (u i) (Gowers.delta (v i) (H (z i))) (x i)) := by
  exact ((h.eval hz hx).mul (Complex.continuous_conj.measurable.comp
    (h.eval hz (hx.add hv)))).mul (Complex.continuous_conj.measurable.comp
      ((h.eval hz (hx.add hu)).mul (Complex.continuous_conj.measurable.comp
        (h.eval hz ((hx.add hu).add hv)))))

lemma square_integrable (z : Torus t) (q : Ext M × Ext M) :
    Integrable (Gowers.delta q.1 (Gowers.delta q.2 (H z))) (Ext.μ M) :=
  (h.integrable z).norm.mono'
    (h.square_meas (z := fun _ => z) (u := fun _ => q.1) (v := fun _ => q.2)
      measurable_const measurable_id measurable_const measurable_const).aestronglyMeasurable
    (Filter.Eventually.of_forall (h.square_bound z q))

lemma S_measurable : Measurable (fun p : Torus t × Ext M × Ext M => S M H p.1 p.2) := by
  have hm : Measurable (fun p : (Torus t × Ext M × Ext M) × Ext M =>
      Gowers.delta p.1.2.1 (Gowers.delta p.1.2.2 (H p.1.1)) p.2) :=
    h.square_meas measurable_fst.fst measurable_snd measurable_fst.snd.fst measurable_fst.snd.snd
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

lemma S_bound (z : Torus t) (q : Ext M × Ext M) : ‖S M H z q‖ ≤ 1 := by
  apply (norm_integral_le_of_norm_le (h.integrable z).norm
    (Filter.Eventually.of_forall (h.square_bound z q))).trans
  rw [Ext.integral_sum _ (h.integrable z).norm]
  exact (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ =>
    tsum_nonneg fun _ => norm_nonneg _) (integrable_const 1)
    (Filter.Eventually.of_forall (h.bound z))).trans (by simp)

end Data
#print axioms Data.square_integrable
#print axioms Data.S_bound
#print axioms Data.S_measurable

end Cyclic.Sharp.Fibre
