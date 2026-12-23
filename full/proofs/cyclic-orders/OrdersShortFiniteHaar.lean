import OrdersTorusDefs

/-! Uniform probability on a finite additive group, including its
product laws on tuples of any length. -/
noncomputable section
namespace Cyclic.Orders.Toral
open MeasureTheory Finset Sharp
open scoped Classical ENNReal BigOperators
set_option autoImplicit false

def finiteHaar (B : Type) [Fintype B] [MeasurableSpace B] : Measure B :=
  (Fintype.card B : ℝ≥0∞)⁻¹ • Measure.count

variable {B : Type} [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]

lemma finiteHaar_singleton (b : B) : finiteHaar B {b} = (Fintype.card B : ℝ≥0∞)⁻¹ := by
  simp [finiteHaar,Measure.smul_apply]

instance finiteHaar_prob (B : Type) [Fintype B] [Nonempty B]
    [MeasurableSpace B] [MeasurableSingletonClass B] : IsProbabilityMeasure (finiteHaar B) where
  measure_univ := by
    rw [finiteHaar,Measure.smul_apply,← Finset.coe_univ,Measure.count_apply_finset,card_univ,
      smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero) (by finiteness)

theorem integral_finiteHaar (f : B → ℝ) : (∫ b, f b ∂finiteHaar B) = 𝔼 b, f b := by
  rw [finiteHaar,integral_smul_measure,integral_count,ENNReal.toReal_inv,ENNReal.toReal_natCast,
    smul_eq_mul,Fintype.expect_eq_sum_div_card,div_eq_inv_mul]

theorem integral_finiteHaar_complex (f : B → ℂ) : (∫ b, f b ∂finiteHaar B) = 𝔼 b, f b := by
  rw [finiteHaar,integral_smul_measure,integral_count,ENNReal.toReal_inv,ENNReal.toReal_natCast,
    Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast,Fintype.expect_eq_sum_div_card,
    div_eq_inv_mul]

theorem law_finiteHaar (B : Type) [Fintype B] [Nonempty B] [MeasurableSpace B]
    [MeasurableSingletonClass B] (J : ℕ) :
    law (finiteHaar B) J = finiteHaar (Args J B) := by
  apply Measure.ext_of_singleton
  intro x
  rw [law,Measure.pi_singleton,finiteHaar_singleton]
  simp only [finiteHaar_singleton,prod_const,card_univ,Fintype.card_fin,Args,
    Fintype.card_fun,Nat.cast_pow,ENNReal.inv_pow]

instance finiteHaar_invariant (B : Type) [AddCommGroup B] [Fintype B]
    [MeasurableSpace B] [MeasurableSingletonClass B] : (finiteHaar B).IsAddLeftInvariant where
  map_add_left_eq_self x := by
    apply Measure.ext_of_singleton
    intro y
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
    have he : (fun b => x+b) ⁻¹' {y} = {y-x} := by
      ext b
      simp only [Set.mem_preimage,Set.mem_singleton_iff,eq_sub_iff_add_eq,add_comm]
    rw [he,finiteHaar_singleton,finiteHaar_singleton]

theorem eq_finiteHaar [AddCommGroup B] (ν : Measure B) [IsProbabilityMeasure ν]
    [ν.IsAddLeftInvariant] : ν = finiteHaar B := by
  let : MeasurableAdd B := ⟨fun _ => measurable_of_countable _,fun _ => measurable_of_countable _⟩
  have he (x : B) : ν {x} = ν {0} := by
    have h := (measurePreserving_add_left ν x).measure_preimage
      (measurableSet_singleton x).nullMeasurableSet
    have h' : (fun y => x+y) ⁻¹' {x} = {0} := by ext y; simp
    rw [h'] at h
    exact h.symm
  have hh : ν.real {0} = (Fintype.card B : ℝ)⁻¹ := by
    have ht := integral_fintype (integrable_const (μ := ν) (1:ℝ))
    simp only [integral_const,measure_univ,ENNReal.toReal_one,Measure.real_def,he,smul_eq_mul,mul_one,
      sum_const,card_univ,nsmul_eq_mul] at ht
    rw [← one_div,eq_div_iff (by positivity),mul_comm]
    exact ht.symm
  apply Measure.ext_of_singleton
  intro b
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top ν _) (measure_ne_top (finiteHaar B) _)).mp
  rw [he,finiteHaar_singleton,ENNReal.toReal_inv,ENNReal.toReal_natCast]
  exact hh

#print axioms finiteHaar_invariant
#print axioms eq_finiteHaar
#print axioms law_finiteHaar
end Cyclic.Orders.Toral
end
