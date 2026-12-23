import SharpGowersOverlapBound

/-! Pointwise control of masked and unmasked slices. -/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal ComplexConjugate
namespace Cyclic.Sharp.Overlap
set_option autoImplicit false

variable {E : Type} [MeasurableSpace E] [AddCommGroup E] [MeasurableAdd₂ E]
variable {m : Measure E} {F : E → ℂ} {K : E → E → ℂ} {B : Set E}

namespace Dominated
variable (h : Dominated m F K)
include h

omit [MeasurableAdd₂ E] in
theorem kernel_meas (z : E) : Measurable (K z) := h.kernel.of_uncurry_left

omit [MeasurableAdd₂ E] in
theorem kernel_bound (z x : E) : ‖K z x‖ ≤ 1 :=
  (h.majorized z x).trans (mul_le_one₀ (h.bound _) (norm_nonneg _) (h.bound _))

variable [m.IsAddLeftInvariant]

theorem kernel_int (z : E) : Integrable (K z) m := by
  have hx : Integrable (fun x => ‖F (x+z)‖^2) m := by
    simpa only [add_comm z] using h.integrable.comp_add_left z
  refine (h.integrable.add hx).mono' (h.kernel_meas z).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  apply le_trans (h.majorized z x)
  change ‖F x‖ * ‖F (x+z)‖ ≤ ‖F x‖^2 + ‖F (x+z)‖^2
  nlinarith [sq_nonneg (‖F x‖ - ‖F (x+z)‖)]

theorem kernel_power_int (z : E) : Integrable (fun x => ‖K z x‖^2) m :=
  (h.kernel_int z).norm.mono' ((h.kernel_meas z).norm.pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _),sq]
      exact mul_le_of_le_one_right (norm_nonneg _) (h.kernel_bound _ _))

theorem kernel_mass (z : E) : Overlap.mass m (K z) ≤ 1 := by
  have hx : Integrable (fun x => ‖F (x+z)‖^2) m := by
    simpa only [add_comm z] using h.integrable.comp_add_left z
  have he : (∫ x, ‖F (x+z)‖^2 ∂m) = ∫ x, ‖F x‖^2 ∂m := by
    simp_rw [add_comm _ z]
    exact integral_add_left_eq_self (fun x => ‖F x‖^2) _
  have hm : (∫ x, 2 * ‖K z x‖ ∂m) ≤ ∫ x, (‖F x‖^2 + ‖F (x+z)‖^2) ∂m := by
    apply integral_mono ((h.kernel_int z).norm.const_mul _) (h.integrable.add hx)
    intro x
    dsimp only [Pi.add_apply]
    nlinarith only [h.majorized z x,sq_nonneg (‖F x‖-‖F (x+z)‖)]
  rw [integral_const_mul,integral_add h.integrable hx,he] at hm
  unfold Overlap.mass
  linarith only [hm,h.mass]

theorem kernel_power (z : E) : power m (K z) ≤ 1 := by
  apply le_trans _ (h.kernel_mass z)
  refine integral_mono (h.kernel_power_int z) (h.kernel_int z).norm fun x => ?_
  rw [sq]
  exact mul_le_of_le_one_right (norm_nonneg _) (h.kernel_bound _ _)

omit [m.IsAddLeftInvariant] in
theorem mask_mass (hB : MeasurableSet B) (hf : m B ≠ ⊤) (z : E) :
    Overlap.mass m (mask K B z) ≤ Restriction.overlap m B z := by
  let T := {x | x ∈ B ∧ x+z ∈ B}
  have ht : MeasurableSet T := Restriction.overlap_set hB z
  have hs : m T ≠ ⊤ := ne_top_of_le_ne_top hf (measure_mono fun _ hx => hx.1)
  have hi : Integrable (T.indicator (fun _ => (1:ℝ))) m :=
    (integrableOn_const hs).integrable_indicator ht
  change _ ≤ m.real T
  rw [← integral_indicator_one ht]
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hi
  exact Eventually.of_forall fun x => by
    change ‖T.indicator (K z) x‖ ≤ T.indicator (fun _ => (1:ℝ)) x
    by_cases hx : x ∈ T
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
      exact h.kernel_bound _ _
    · simp [hx]

variable [SFinite m]

theorem S_sq_int (z : E) : Integrable (fun q => ‖S m K z q‖^2) (m.prod m) :=
  raw_power_int (h.kernel_meas _) (h.kernel_int _) (h.kernel_meas _)
    (h.kernel_bound _) (h.kernel_power_int _)

theorem SB_sq_int (hB : MeasurableSet B) (z : E) :
    Integrable (fun q => ‖SB m K B z q‖^2) (m.prod m) :=
  raw_power_int ((mask_measurable h.kernel hB).of_uncurry_left)
    ((h.kernel_int z).indicator (Restriction.overlap_set hB z))
    (h.kernel_meas _) (h.kernel_bound _) (h.kernel_power_int _)

theorem S_slice (z : E) :
    (∫ q, ‖S m K z q‖^2 ∂m.prod m) ≤ power m (K z) := by
  apply le_trans (raw_power (h.kernel_meas _) (h.kernel_int z) (h.kernel_meas _)
    (h.kernel_bound _) (h.kernel_power_int z))
  have ht : Overlap.mass m (K z) * power m (K z) ≤ power m (K z) :=
    mul_le_of_le_one_left (power_nn _ _) (h.kernel_mass _)
  apply le_trans (pow_le_pow_left₀ (mul_nonneg (mass_nn _ _) (power_nn _ _)) ht 2)
  rw [sq]
  exact mul_le_of_le_one_right (power_nn _ _) (h.kernel_power _)

theorem SB_slice (hB : MeasurableSet B) (hf : m B ≠ ⊤) (z : E) :
    (∫ q, ‖SB m K B z q‖^2 ∂m.prod m) ≤ Restriction.overlap m B z ^ 2 := by
  apply le_trans (raw_power (A := mask K B z)
    ((mask_measurable h.kernel hB).of_uncurry_left)
    ((h.kernel_int z).indicator (Restriction.overlap_set hB z))
    (h.kernel_meas _) (h.kernel_bound _) (h.kernel_power_int z))
  apply pow_le_pow_left₀ (mul_nonneg (mass_nn _ _) (power_nn _ _))
  exact (mul_le_of_le_one_right (mass_nn _ _) (h.kernel_power _)).trans (h.mask_mass hB hf z)

theorem sb_le (hB : MeasurableSet B) (hf : m B ≠ ⊤) (z : E) :
    sb m K B z ≤ Restriction.overlap m B z :=
  Real.sqrt_le_iff.mpr ⟨measureReal_nonneg,h.SB_slice hB hf z⟩

end Dominated
#print axioms Dominated.SB_slice
#print axioms Dominated.S_slice
end Cyclic.Sharp.Overlap
