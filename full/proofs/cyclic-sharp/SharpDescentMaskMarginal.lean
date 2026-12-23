import SharpDescentMaskError
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! Every mask vertex is Haar distributed. This gives L¹ stability of
the mixed cube integral even for measurable inputs and without any
dimension loss. -/
noncomputable section
namespace Cyclic.Sharp.Vertical
open MeasureTheory UnitAddTorus Finset
open scoped Classical ComplexConjugate
set_option autoImplicit false

variable {k d : ℕ} {f g : Vtx → Torus d → ℂ}

def atVertex (k d : ℕ) (w : Vtx) : Mask k d →+ Torus d :=
  AddMonoidHom.mk' (fun h => mask h w) (by
    intro h h'
    rw [mask,mask,mask,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    split <;> simp)

lemma atVertex_onto (k d : ℕ) (w : Vtx) : Function.Surjective (atVertex k d w) := by
  intro x
  let i : Coeff k := ⟨∅,by simp⟩
  refine ⟨Pi.single i x,?_⟩
  change mask (Pi.single i x) w = x
  rw [mask,sum_eq_single i]
  · simp [i]
  · intro j _ hj; simp [hj]
  · simp

theorem mask_preserving (k d : ℕ) (w : Vtx) :
    MeasurePreserving (fun h : Mask k d => mask h w) (maskMeasure k d) (haar d) := by
  let : BorelSpace (Mask k d) := Pi.borelSpace (X := fun _ : Coeff k => Torus d)
  let : Measure.IsAddHaarMeasure (maskMeasure k d) :=
    Measure.pi.isAddHaarMeasure (fun _ : Coeff k => haar d)
  have hc : Continuous (atVertex k d w) := mask_continuous w
  let : Measure.IsAddHaarMeasure ((maskMeasure k d).map (atVertex k d w)) :=
    Measure.isAddHaarMeasure_map_of_isFiniteMeasure _ _ hc (atVertex_onto k d w)
  let : IsProbabilityMeasure ((maskMeasure k d).map (atVertex k d w)) :=
    Measure.isProbabilityMeasure_map hc.measurable.aemeasurable
  exact ⟨hc.measurable,Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure
    ((maskMeasure k d).map (atVertex k d w)) _⟩

lemma weight_measurable {X : Type} [MeasurableSpace X] {g : X → Vtx → ℂ}
    (hg : ∀ w, Measurable (fun x => g x w)) : Measurable (fun x => weight (g x)) := by
  apply Finset.measurable_prod
  intro w _
  unfold Gowers.twist
  split
  · exact hg w
  · exact Complex.continuous_conj.measurable.comp (hg w)

lemma weight_bound (g : Vtx → ℂ) (hg : ∀ w, ‖g w‖ ≤ 1) : ‖weight g‖ ≤ 1 := by
  rw [weight,norm_prod]
  exact prod_le_one (fun _ _ => norm_nonneg _) (fun w _ => by rw [Gowers.norm_twist]; exact hg _)

lemma UnitFamily.integrable (hf : UnitFamily f) (k : ℕ) :
    Integrable (fun h : Mask k d => weight (fun w => f w (mask h w))) (maskMeasure k d) := by
  have hm (w : Vtx) : Measurable (fun h : Mask k d => f w (mask h w)) :=
    (hf.1 w).comp (mask_continuous w).measurable
  exact Integrable.of_bound (weight_measurable (g := fun h w => f w (mask h w)) hm).aestronglyMeasurable
    1 (Filter.Eventually.of_forall (fun _ => weight_bound _ (fun _ => hf.2 _ _)))

lemma weight_diff (a b : Vtx → ℂ) (ha : ∀ w, ‖a w‖ ≤ 1) (hb : ∀ w, ‖b w‖ ≤ 1) :
    ‖weight a - weight b‖ ≤ ∑ w, ‖a w - b w‖ := by
  refine le_trans (prod_dist univ (fun w : Vtx => Gowers.twist w.card (a w))
    (fun w => Gowers.twist w.card (b w)) (fun w => by rw [Gowers.norm_twist]; exact ha w)
    (fun w => by rw [Gowers.norm_twist]; exact hb w)) ?_
  apply sum_le_sum
  intro w _
  unfold Gowers.twist
  split
  · exact le_rfl
  · rw [← map_sub,Complex.norm_conj]

theorem integral_close (k : ℕ) (hf : UnitFamily f) (hg : UnitFamily g) {ε : ℝ}
    (he : ∀ w, (∫ x, ‖f w x - g w x‖ ∂haar d) ≤ ε) :
    ‖maskIntegral k f - maskIntegral k g‖ ≤ 16*ε := by
  let u := fun w (h : Mask k d) => ‖f w (mask h w) - g w (mask h w)‖
  have hi (w : Vtx) : Integrable (u w) (maskMeasure k d) :=
    (mask_preserving k d w).integrable_comp_of_integrable
      (((hf.square w).integrable (by norm_num)).sub ((hg.square w).integrable (by norm_num))).norm
  have hu (w : Vtx) : (∫ h, u w h ∂maskMeasure k d) ≤ ε := by
    apply le_trans _ (he w)
    have hh := mask_preserving k d w
    rw [← hh.map_eq]
    exact (integral_map (μ := maskMeasure k d) hh.measurable.aemeasurable
      (((hf.1 w).sub (hg.1 w)).norm.aestronglyMeasurable)).symm.le
  rw [maskIntegral,maskIntegral,← integral_sub (hf.integrable k) (hg.integrable k)]
  apply (norm_integral_le_of_norm_le (integrable_finsetSum univ fun w _ => hi w)
    (Filter.Eventually.of_forall (fun h =>
      weight_diff (fun w => f w (mask h w)) (fun w => g w (mask h w))
        (fun _ => hf.2 _ _) (fun _ => hg.2 _ _)))).trans
  rw [integral_finsetSum _ (fun w _ => hi w)]
  simpa [Vtx,Gowers.Slots] using (sum_le_sum (s := univ) (fun w _ => hu w))

#print axioms mask_preserving
#print axioms integral_close

end Cyclic.Sharp.Vertical
