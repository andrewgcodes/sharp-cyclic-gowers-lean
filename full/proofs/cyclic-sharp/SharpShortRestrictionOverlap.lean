import SharpShortRestrictionScalar

/-! The Haar autocorrelation of a nonnegative integrable density has
integral equal to the square of its mass. The overlap of a finite-measure
set is the case of its indicator. -/

noncomputable section
namespace Cyclic.Sharp.Restriction
open MeasureTheory
open scoped Classical ENNReal
set_option autoImplicit false

variable {X : Type} [MeasurableSpace X] [AddCommGroup X] [MeasurableAdd₂ X]

def corr (μ : Measure X) (b : X → ℝ) (z : X) := ∫ x, b x * b (x+z) ∂μ

def overlap (μ : Measure X) (B : Set X) (z : X) := μ.real {x | x ∈ B ∧ x+z ∈ B}

variable {μ : Measure X} [SFinite μ] [μ.IsAddLeftInvariant] {B : Set X} {b : X → ℝ}

omit [μ.IsAddLeftInvariant] in
lemma corr_measurable (μ : Measure X) [SFinite μ] (hb : Measurable b) :
    Measurable (corr μ b) := by
  have he : Measurable (Function.uncurry fun x z => b x * b (x+z)) :=
    (hb.comp measurable_fst).mul (hb.comp (measurable_fst.add measurable_snd))
  exact he.stronglyMeasurable.integral_prod_left.measurable

omit [SFinite μ] [μ.IsAddLeftInvariant] [MeasurableAdd₂ X] in
lemma corr_nonneg (μ : Measure X) (hb : ∀ x, 0 ≤ b x) (z : X) :
    0 ≤ corr μ b z :=
  integral_nonneg (fun x => mul_nonneg (hb x) (hb (x+z)))

omit [SFinite μ] [μ.IsAddLeftInvariant] [MeasurableAdd₂ X] in
lemma corr_le (hi : Integrable b μ) (hb : ∀ x, 0 ≤ b x) (hu : ∀ x, b x ≤ 1) (z : X) :
    corr μ b z ≤ ∫ x, b x ∂μ := by
  apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => mul_nonneg (hb _) (hb _)) hi
  exact Filter.Eventually.of_forall fun x => mul_le_of_le_one_right (hb x) (hu _)

theorem corr_integral (hm : Measurable b) (hi : Integrable b μ) (hn : ∀ x, 0 ≤ b x) :
    Integrable (corr μ b) μ ∧ (∫ z, corr μ b z ∂μ) = (∫ x, b x ∂μ)^2 := by
  let f : X × X → ℝ := fun u => b u.1 * b (u.1+u.2)
  have hf : Measurable f :=
    (hm.comp measurable_fst).mul (hm.comp (measurable_fst.add measurable_snd))
  have he (x) : (∫ z, f (x,z) ∂μ) = b x * ∫ z, b z ∂μ := by
    dsimp only [f]
    rw [integral_const_mul,integral_add_left_eq_self]
  have hf' : Integrable f (μ.prod μ) := by
    apply (integrable_prod_iff hf.aestronglyMeasurable).mpr
    refine ⟨Filter.Eventually.of_forall (fun x => (hi.comp_add_left x).const_mul (b x)),?_⟩
    have hv (x z : X) : ‖f (x,z)‖ = f (x,z) :=
      (Real.norm_eq_abs _).trans (abs_of_nonneg (mul_nonneg (hn _) (hn _)))
    simp_rw [hv,he]
    exact hi.mul_const _
  refine ⟨hf'.integral_prod_right,?_⟩
  change (∫ z, ∫ x, f (x,z) ∂μ ∂μ) = _
  rw [← integral_prod_symm f hf',integral_prod f hf']
  simp_rw [he]
  rw [integral_mul_const,sq]

omit [SFinite μ] [μ.IsAddLeftInvariant] in
lemma overlap_set (hB : MeasurableSet B) (z : X) :
    MeasurableSet {x | x ∈ B ∧ x + z ∈ B} := hB.inter ((measurable_add_const z) hB)

omit [SFinite μ] [μ.IsAddLeftInvariant] in
lemma overlap_eq (μ : Measure X) (hB : MeasurableSet B) :
    overlap μ B = corr μ (B.indicator (1 : X → ℝ)) := by
  funext z
  rw [overlap,← integral_indicator_one (overlap_set hB z),corr]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  by_cases hx : x ∈ B <;> simp [Set.indicator,hx]

theorem overlap_integral (hB : MeasurableSet B) (hfin : μ B ≠ ⊤) :
    Integrable (overlap μ B) μ ∧ (∫ z, overlap μ B z ∂μ) = μ.real B ^ 2 := by
  have hi : Integrable (B.indicator (1 : X → ℝ)) μ :=
    (integrableOn_const hfin).integrable_indicator hB
  have hm : Measurable (B.indicator (1 : X → ℝ)) := measurable_const.indicator hB
  rw [overlap_eq μ hB,← integral_indicator_one (μ := μ) hB]
  exact corr_integral hm hi (fun x => by simp [Set.indicator]; split <;> norm_num)

#print axioms corr_integral
#print axioms overlap_integral
end Cyclic.Sharp.Restriction
end
