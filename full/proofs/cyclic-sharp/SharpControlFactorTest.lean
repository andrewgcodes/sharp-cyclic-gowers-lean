import SharpControlFactorSpace

/-! Extract continuous invariant tests from bounded measurable tests or
from conditional expectations for the invariant sigma algebra. -/
noncomputable section
namespace Cyclic.Sharp.Transfer
open Coord MeasureTheory
open scoped NNReal ComplexConjugate
set_option autoImplicit false
variable {d : ℕ} {G : Model d} {P : Vec d → Prop} {η : ℝ}
  {f g : G.Space → ℂ} {Y : Type} [MetricSpace Y] [CompactSpace Y] {q : G.Space → Y}

lemma pairing_stability (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1)
    {u : G.Space → ℂ} (hg : Measurable g) (hbg : ∀ x, ‖g x‖ ≤ 1)
    (hu : Measurable u) (hbu : ∀ x, ‖u x‖ ≤ 1) {ε : ℝ}
    (he : (∫ x, ‖g x-u x‖ ∂G.haar) ≤ ε) :
    ‖∫ x, f x * conj (g x) ∂G.haar‖ ≤ ε + ‖∫ x, f x * conj (u x) ∂G.haar‖ := by
  apply (norm_le_norm_sub_add _ (∫ x, f x * conj (u x) ∂G.haar)).trans
  apply add_le_add_left
  rw [← integral_sub (pair_integrable hf hb hg hbg) (pair_integrable hf hb hu hbu)]
  apply (norm_integral_le_integral_norm _).trans
  apply le_trans _ he
  apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    ((unit_integrable hg hbg).sub (unit_integrable hu hbu)).norm
  filter_upwards with x
  simp only [Pi.sub_apply,← mul_sub,← map_sub,norm_mul,Complex.norm_conj]
  exact mul_le_of_le_one_left (norm_nonneg _) (hb x)

namespace Represents
variable (h : Represents G P q)
include h

lemma bounded_approx (hg : Measurable g) (hb : ∀ y, ‖g y‖ ≤ 1)
    (hi : constantAlong G P g) (hη : 0 < η) :
    ∃ u : G.Space → ℂ, Continuous u ∧ (∀ x, ‖u x‖ ≤ 1) ∧ constantAlong G P u ∧
      (∫ x, ‖g x-u x‖ ∂G.haar) ≤ η := by
  let _ := borel Y
  let _ : BorelSpace Y := ⟨rfl⟩
  let _ := Measure.isProbabilityMeasure_map (μ := G.haar) h.continuous.measurable.aemeasurable
  have hm : Measurable[kernelSigma G P] g := by
    intro t ht
    exact ⟨hg ht,fun x k hk => congrArg (fun z => z ∈ t) (hi x k hk)⟩
  rw [h.sigma] at hm
  obtain ⟨v,hv,he⟩ := Measurable.exists_eq_measurable_comp (f := q) hm
  have hb' (y) : ‖v y‖ ≤ 1 := by
    obtain ⟨x,rfl⟩ := h.surjective y
    rw [he] at hb
    exact hb x
  obtain ⟨u,_,hu,hu',he'⟩ := bounded_integral_approx (μ := G.haar.map q) hv hb' hη
  refine ⟨u ∘ q,hu.continuous.comp h.continuous,fun x => hu' _,
    fun x k hk => congrArg u (h.invariant x k hk),?_⟩
  have hm' : Measurable (fun y => ‖v y - u y‖) := (hv.sub hu.continuous.measurable).norm
  rw [integral_map h.continuous.measurable.aemeasurable hm'.aestronglyMeasurable] at he'
  rw [he]
  exact he'

lemma from_measurable (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1)
    (hg : Measurable g) (hbg : ∀ x, ‖g x‖ ≤ 1)
    (hi : constantAlong G P g) (hη : 0 < η)
    (hc : η ≤ ‖∫ x, f x * conj (g x) ∂G.haar‖) :
    ∃ u : G.Space → ℂ, Continuous u ∧ (∀ x, ‖u x‖ ≤ 1) ∧ constantAlong G P u ∧
      η/2 ≤ ‖∫ x, f x * conj (u x) ∂G.haar‖ := by
  obtain ⟨u,hu,hbu,hi',he⟩ := h.bounded_approx hg hbg hi (half_pos hη)
  have h' := pairing_stability hf hb hg hbg hu.measurable hbu he
  exact ⟨u,hu,hbu,hi',by linarith⟩

lemma from_mass (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1) (hη : 0 < η)
    (hm : η ≤ ∫ x, ‖G.haar[f | kernelSigma G P] x‖^2 ∂G.haar) :
    ∃ u : G.Space → ℂ, Continuous u ∧ (∀ x, ‖u x‖ ≤ 1) ∧ constantAlong G P u ∧
      η/2 ≤ ‖∫ x, f x * conj (u x) ∂G.haar‖ := by
  let _ := borel Y
  let _ : BorelSpace Y := ⟨rfl⟩
  let _ := Measure.isProbabilityMeasure_map (μ := G.haar) h.continuous.measurable.aemeasurable
  have hp : MeasurePreserving q G.haar (G.haar.map q) := ⟨h.continuous.measurable,rfl⟩
  rw [h.sigma] at hm
  obtain ⟨v,K,hl,hb',he⟩ := conditional_test hp hf hb hη hm
  exact ⟨v ∘ q,hl.continuous.comp h.continuous,fun _ => hb' _,
    fun x k hk => congrArg v (h.invariant x k hk),he⟩

#print axioms bounded_approx
#print axioms from_measurable
#print axioms from_mass
end Represents
end Cyclic.Sharp.Transfer
