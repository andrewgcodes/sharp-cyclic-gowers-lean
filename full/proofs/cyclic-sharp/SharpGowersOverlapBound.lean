import SharpGowersOverlapCS

/-! Integration in the two independent shifts costs precisely the
square of the L² mass in the other two vertices. -/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal ComplexConjugate
namespace Cyclic.Sharp.Overlap
set_option autoImplicit false

variable {E : Type} [MeasurableSpace E] [AddCommGroup E] [MeasurableAdd₂ E]
variable {m : Measure E} {F : E → ℂ} {K : E → E → ℂ} {B : Set E}

variable {A G : E → ℂ} [SFinite m] [m.IsAddLeftInvariant]

def mass (m : Measure E) (A : E → ℂ) : ℝ := ∫ x, ‖A x‖ ∂m
def power (m : Measure E) (G : E → ℂ) : ℝ := ∫ x, ‖G x‖^2 ∂m

omit [SFinite m] [m.IsAddLeftInvariant] [AddCommGroup E] [MeasurableAdd₂ E] in
theorem mass_nn (m : Measure E) (A : E → ℂ) : 0 ≤ mass m A := integral_nonneg fun _ => norm_nonneg _

omit [SFinite m] [m.IsAddLeftInvariant] [AddCommGroup E] [MeasurableAdd₂ E] in
theorem power_nn (m : Measure E) (A : E → ℂ) : 0 ≤ power m A := integral_nonneg fun _ => sq_nonneg _

omit [SFinite m] [m.IsAddLeftInvariant] [MeasurableAdd₂ E] [MeasurableSpace E] in
theorem major_nn (A G : E → ℂ) (x : E) (q : E × E) : 0 ≤ major A G x q :=
  mul_nonneg (norm_nonneg _) (sq_nonneg _)

omit [SFinite m] in
theorem major_int_at (hi : Integrable (fun x => ‖G x‖^2) m) (x : E) :
    Integrable (major A G x) (m.prod m) := by
  have hf := hi.comp_add_left x
  unfold major
  simpa only [middle,mul_pow] using (hf.mul_prod hf).const_mul ‖A x‖

theorem major_at (m : Measure E) [SFinite m] [m.IsAddLeftInvariant] (A G : E → ℂ) (x : E) :
    (∫ q, major A G x q ∂m.prod m) = ‖A x‖ * (power m G)^2 := by
  simp only [major,middle,mul_pow,integral_const_mul]
  rw [integral_prod_mul (fun y => ‖G (x+y)‖^2) (fun y => ‖G (x+y)‖^2)]
  rw [integral_add_left_eq_self (fun y => ‖G y‖^2),power,sq]

theorem major_int (hA : Measurable A) (ha : Integrable A m) (hg : Measurable G)
    (hi : Integrable (fun x => ‖G x‖^2) m) :
    Integrable (Function.uncurry (major A G)) (m.prod (m.prod m)) := by
  have hmeas : AEStronglyMeasurable (Function.uncurry (major A G)) (m.prod (m.prod m)) := by
    have he : Measurable (fun t : E × (E × E) => middle G t.2 t.1 ^ 2) := by
      unfold middle; fun_prop
    exact ((hA.comp measurable_fst).norm.mul he).aestronglyMeasurable
  rw [integrable_prod_iff hmeas]
  refine ⟨Eventually.of_forall (major_int_at hi),?_⟩
  simp only [Function.uncurry,Real.norm_of_nonneg (major_nn _ _ _ _),major_at]
  exact ha.norm.mul_const _

theorem major_integral (hA : Measurable A) (ha : Integrable A m) (hg : Measurable G)
    (hi : Integrable (fun x => ‖G x‖^2) m) :
    (∫ q, ∫ x, major A G x q ∂m ∂m.prod m) = mass m A * power m G ^ 2 := by
  rw [← integral_integral_swap (major_int hA ha hg hi)]
  simp only [major_at,integral_mul_const,mass]

theorem raw_power_int (hA : Measurable A) (ha : Integrable A m) (hg : Measurable G)
    (hb : ∀ x, ‖G x‖ ≤ 1) (hi : Integrable (fun x => ‖G x‖^2) m) :
    Integrable (fun q => ‖raw m A G q‖^2) (m.prod m) := by
  have ht := (major_int hA ha hg hi).integral_prod_right.const_mul (mass m A)
  refine ht.mono' ((raw_measurable hA hg).norm.pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun q => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact raw_sq hA ha hg hb q

theorem raw_power (hA : Measurable A) (ha : Integrable A m) (hg : Measurable G)
    (hb : ∀ x, ‖G x‖ ≤ 1) (hi : Integrable (fun x => ‖G x‖^2) m) :
    (∫ q, ‖raw m A G q‖^2 ∂m.prod m) ≤ (mass m A * power m G)^2 := by
  have ht : Integrable (fun q => mass m A * ∫ x, major A G x q ∂m) (m.prod m) :=
    (major_int hA ha hg hi).integral_prod_right.const_mul _
  apply (integral_mono (raw_power_int hA ha hg hb hi) ht (raw_sq hA ha hg hb)).trans
  rw [integral_const_mul,major_integral hA ha hg hi]
  exact le_of_eq (by ring)

#print axioms raw_power
end Cyclic.Sharp.Overlap
