import SharpGowersOverlapSlice

/-! Global L² bounds and Fubini for the unmasked and masked correlations.
The two bounds do not require finite measure of the mask. -/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal ComplexConjugate
namespace Cyclic.Sharp.Overlap
set_option autoImplicit false

variable {E : Type} [MeasurableSpace E] [AddCommGroup E] [MeasurableAdd₂ E]
variable {m : Measure E} {F : E → ℂ} {K : E → E → ℂ} {B : Set E}

variable [SFinite m] [m.IsAddLeftInvariant]

omit [m.IsAddLeftInvariant] [MeasurableAdd₂ E] [AddCommGroup E] in
theorem square_joint {G : E → E × E → ℂ} {b : E → ℝ}
    (hm : Measurable (Function.uncurry G)) (hi : ∀ z, Integrable (fun q => ‖G z q‖^2) (m.prod m))
    (hb : Integrable b m) (hs : ∀ z, (∫ q, ‖G z q‖^2 ∂m.prod m) ≤ b z) :
    Integrable (fun r : E × E × E => ‖G r.1 r.2‖^2) (m.prod (m.prod m)) ∧
    (∫ r : E × E × E, ‖G r.1 r.2‖^2 ∂m.prod (m.prod m)) ≤ ∫ z, b z ∂m := by
  have hm' : Measurable (fun r : E × E × E => ‖G r.1 r.2‖^2) := hm.norm.pow_const _
  have hz : Measurable (fun z => ∫ q, ‖G z q‖^2 ∂m.prod m) :=
    hm'.stronglyMeasurable.integral_prod_right.measurable
  have ht : Integrable (fun z => ∫ q, ‖G z q‖^2 ∂m.prod m) m := by
    apply hb.mono' hz.aestronglyMeasurable
    refine Eventually.of_forall fun z => ?_
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => sq_nonneg _))]
    exact hs _
  have hu : Integrable (fun r : E × E × E => ‖G r.1 r.2‖^2) (m.prod (m.prod m)) := by
    rw [integrable_prod_iff hm'.aestronglyMeasurable]
    refine ⟨Eventually.of_forall hi,?_⟩
    simp only [Real.norm_of_nonneg (sq_nonneg _)]
    exact ht
  exact ⟨hu,(integral_prod _ hu).le.trans (integral_mono ht hb hs)⟩

namespace Dominated
variable (h : Dominated m F K)
include h

theorem kernel_total :
    Integrable (fun z => power m (K z)) m ∧ (∫ z, power m (K z) ∂m) ≤ 1 := by
  let f := fun x => ‖F x‖^2
  have hf : Measurable f := h.measurable.norm.pow_const _
  have hn : ∀ x, 0 ≤ f x := fun _ => sq_nonneg _
  have hb (x) : f x ≤ 1 := (pow_le_pow_left₀ (norm_nonneg _) (h.bound x) 2).trans_eq (one_pow _)
  obtain ⟨hi,he⟩ := Restriction.corr_integral hf h.integrable hn
  have hm : Measurable (fun z => power m (K z)) :=
    (h.kernel.norm.pow_const 2).stronglyMeasurable.integral_prod_right.measurable
  have hs (z) : power m (K z) ≤ Restriction.corr m f z := by
    have hh : Integrable (fun x => f x * f (x+z)) m :=
      h.integrable.mul_bdd (c := 1) (hf.comp (measurable_id.add measurable_const)).aestronglyMeasurable
        (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (hn _)]; exact hb _)
    refine integral_mono (h.kernel_power_int z) hh fun x => ?_
    rw [show f x = _ from rfl, show f (x+z) = _ from rfl,← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (h.majorized z x) _
  have ht : Integrable (fun z => power m (K z)) m :=
    hi.mono' hm.aestronglyMeasurable (Eventually.of_forall fun z => by
      rw [Real.norm_of_nonneg (power_nn _ _)]; exact hs z)
  refine ⟨ht, (integral_mono ht hi hs).trans ?_⟩
  rw [he]
  exact (pow_le_pow_left₀ (integral_nonneg hn) h.mass 2).trans_eq (one_pow _)

theorem SB_power (hB : MeasurableSet B) (z : E) :
    (∫ q, ‖SB m K B z q‖^2 ∂m.prod m) ≤ power m (K z) := by
  have hm : Overlap.mass m (mask K B z) ≤ Overlap.mass m (K z) :=
    integral_mono ((h.kernel_int z).indicator (Restriction.overlap_set hB z)).norm
      (h.kernel_int z).norm (fun _ => norm_indicator_le_norm_self _ _)
  apply le_trans (raw_power (A := mask K B z)
    ((mask_measurable h.kernel hB).of_uncurry_left)
    ((h.kernel_int z).indicator (Restriction.overlap_set hB z))
    (h.kernel_meas _) (h.kernel_bound _) (h.kernel_power_int z))
  have ht := mul_le_of_le_one_left (power_nn m (K z)) (hm.trans (h.kernel_mass z))
  apply le_trans (pow_le_pow_left₀ (mul_nonneg (mass_nn _ _) (power_nn _ _)) ht 2)
  rw [sq]
  exact mul_le_of_le_one_right (power_nn _ _) (h.kernel_power _)

theorem S_total :
    Integrable (fun r : E × E × E => ‖S m K r.1 r.2‖^2) (m.prod (m.prod m)) ∧
    (∫ r : E × E × E, ‖S m K r.1 r.2‖^2 ∂m.prod (m.prod m)) ≤ 1 := by
  obtain ⟨hi,he⟩ := h.kernel_total
  obtain ⟨hs,hl⟩ := square_joint h.S_measurable h.S_sq_int hi h.S_slice
  exact ⟨hs,hl.trans he⟩

theorem SB_total (hB : MeasurableSet B) :
    Integrable (fun r : E × E × E => ‖SB m K B r.1 r.2‖^2) (m.prod (m.prod m)) ∧
    (∫ r : E × E × E, ‖SB m K B r.1 r.2‖^2 ∂m.prod (m.prod m)) ≤ 1 := by
  obtain ⟨hi,he⟩ := h.kernel_total
  obtain ⟨hs,hl⟩ := square_joint (h.SB_measurable hB) (h.SB_sq_int hB) hi (h.SB_power hB)
  exact ⟨hs,hl.trans he⟩

end Dominated

omit [SFinite m] [m.IsAddLeftInvariant] [MeasurableAdd₂ E] in
theorem s_square (m : Measure E) (K : E → E → ℂ) (z : E) :
    s m K z ^ 2 = ∫ q, ‖S m K z q‖^2 ∂m.prod m :=
  Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

omit [SFinite m] [m.IsAddLeftInvariant] [MeasurableAdd₂ E] in
theorem sb_square (m : Measure E) (K : E → E → ℂ) (B : Set E) (z : E) :
    sb m K B z ^ 2 = ∫ q, ‖SB m K B z q‖^2 ∂m.prod m :=
  Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

theorem Dominated.s_total (h : Dominated m F K) :
    Integrable (fun z => s m K z^2) m ∧ (∫ z, s m K z^2 ∂m) ≤ 1 := by
  obtain ⟨hi,ht⟩ := h.S_total
  rw [integral_prod _ hi] at ht
  simp only [s_square]
  exact ⟨hi.integral_prod_left,ht⟩

theorem Dominated.sb_total (h : Dominated m F K) (hB : MeasurableSet B) :
    Integrable (fun z => sb m K B z^2) m ∧ (∫ z, sb m K B z^2 ∂m) ≤ 1 := by
  obtain ⟨hi,ht⟩ := h.SB_total hB
  rw [integral_prod _ hi] at ht
  simp only [sb_square]
  exact ⟨hi.integral_prod_left,ht⟩

#print axioms Dominated.S_total
#print axioms Dominated.SB_total
end Cyclic.Sharp.Overlap
