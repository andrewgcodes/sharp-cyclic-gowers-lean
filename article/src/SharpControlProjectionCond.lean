import SharpControlProjectionMass
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.FactorsThrough

/-! From Mathlib's conditional expectation to pairings on a factor.
Doob–Dynkin gives a representative on the target. Clipping makes it
everywhere bounded and the pull-out property verifies the pairings. -/
noncomputable section
namespace Cyclic.Sharp.Transfer
open MeasureTheory
open scoped NNReal ComplexConjugate
set_option autoImplicit false
variable {X Y : Type} [mX : MeasurableSpace X] [MetricSpace Y] [CompactSpace Y]
  [mY : MeasurableSpace Y] [BorelSpace Y] {μ : Measure X} {ν : Measure Y}
  [IsProbabilityMeasure μ] {η : ℝ} {f : X → ℂ} {g : Y → ℂ} {q : X → Y}

/-- Squared L² mass of the conditional expectation, on the original
space with the sigma algebra pulled back from the target. -/
def projectionMass (μ : Measure X) (q : X → Y) (f : X → ℂ) :=
  ∫ x, ‖μ[f | MeasurableSpace.comap q mY] x‖^2 ∂μ

omit [MetricSpace Y] [CompactSpace Y] [BorelSpace Y] [IsProbabilityMeasure μ] in
lemma projected_rep (μ : Measure X) (q : X → Y) (hb : ∀ x, ‖f x‖ ≤ 1) :
    ∃ g : Y → ℂ, Measurable g ∧ (∀ y, ‖g y‖ ≤ 1) ∧
      μ[f | MeasurableSpace.comap q mY] =ᵐ[μ] g ∘ q := by
  let m := MeasurableSpace.comap q mY
  have hs : StronglyMeasurable[m] μ[f | m] := stronglyMeasurable_condExp
  obtain ⟨h,hh,he⟩ := StronglyMeasurable.exists_eq_measurable_comp (f := q) hs
  have hl : LipschitzWith 1 Coord.clip := LipschitzWith.of_dist_le_mul fun z w => by
    simpa only [dist_eq_norm_sub,NNReal.coe_one,one_mul] using Coord.clip_contract z w
  refine ⟨Coord.clip ∘ h,hl.continuous.measurable.comp hh.measurable,fun _ => Coord.norm_clip _,?_⟩
  have ht := ae_bdd_norm_condExp_of_ae_bdd_norm (μ := μ) (m := m) (Filter.Eventually.of_forall hb)
  change μ[f | m] =ᵐ[μ] (Coord.clip ∘ h) ∘ q
  rw [he] at ht ⊢
  filter_upwards [ht] with x hx
  exact (Coord.clip_eq hx).symm

lemma pairings_of_conditional (hq : MeasurePreserving q μ ν) (hf : Integrable f μ)
    (hg : Measurable g)
    (he : μ[f | MeasurableSpace.comap q mY] =ᵐ[μ] g ∘ q) :
    Pairings μ ν q f g := by
  intro h hh
  have hm : MeasurableSpace.comap q mY ≤ mX := hq.measurable.comap_le
  have hq' : Measurable[MeasurableSpace.comap q mY] q := Measurable.of_comap_le le_rfl
  let k := fun x => conj (h (q x))
  have hk : StronglyMeasurable[MeasurableSpace.comap q mY] k :=
    (Complex.continuous_conj.measurable.comp (hh.measurable.comp hq')).stronglyMeasurable
  obtain ⟨R,hR⟩ := isCompact_univ.exists_bound_of_continuousOn hh.continuousOn
  have hb : ∀ᵐ x ∂μ, ‖k x‖ ≤ R :=
    Filter.Eventually.of_forall fun x => by simpa only [k,Complex.norm_conj] using hR (q x) (Set.mem_univ _)
  have hi := condExp_stronglyMeasurable_bilin_of_bound (ContinuousLinearMap.mul ℝ ℂ).flip
    hm hk hf R hb
  have hi' : μ[fun x => f x * k x | MeasurableSpace.comap q mY] =ᵐ[μ] fun x => μ[f | MeasurableSpace.comap q mY] x * k x := hi
  have hh' : Measurable (fun y => g y * conj (h y)) :=
    hg.mul (Complex.continuous_conj.measurable.comp hh.measurable)
  rw [← hq.map_eq,integral_map hq.measurable.aemeasurable hh'.aestronglyMeasurable]
  change (∫ x, f x * k x ∂μ) = ∫ x, g (q x) * k x ∂μ
  rw [← integral_condExp hm]
  apply integral_congr_ae
  filter_upwards [hi',he] with x hx he'
  exact hx.trans (congrArg (· * k x) he')

omit [MetricSpace Y] [BorelSpace Y] [CompactSpace Y] [IsProbabilityMeasure μ] in
lemma mass_of_conditional (hq : MeasurePreserving q μ ν) (hg : Measurable g)
    (he : μ[f | MeasurableSpace.comap q mY] =ᵐ[μ] g ∘ q) :
    projectionMass μ q f = ∫ y, ‖g y‖^2 ∂ν := by
  have hh : Measurable (fun y => ‖g y‖^2) := hg.norm.pow_const _
  rw [projectionMass,← hq.map_eq,integral_map hq.measurable.aemeasurable hh.aestronglyMeasurable]
  exact integral_congr_ae (he.mono fun x hx => congrArg (fun z => ‖z‖^2) hx)

theorem conditional_test [IsProbabilityMeasure ν] (hq : MeasurePreserving q μ ν)
    (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1) (hη : 0 < η) (hm : η ≤ projectionMass μ q f) :
    ∃ h : Y → ℂ, ∃ K : ℝ≥0, LipschitzWith K h ∧ (∀ y, ‖h y‖ ≤ 1) ∧
      η/2 ≤ ‖∫ x, f x * conj (h (q x)) ∂μ‖ := by
  obtain ⟨g,hg,hg',he⟩ := projected_rep μ q hb
  rw [mass_of_conditional hq hg he] at hm
  exact (pairings_of_conditional hq (unit_integrable hf hb) hg he).lipschitz_test hg hg' hη hm

#print axioms projected_rep
#print axioms pairings_of_conditional
#print axioms mass_of_conditional
#print axioms conditional_test
end Cyclic.Sharp.Transfer
