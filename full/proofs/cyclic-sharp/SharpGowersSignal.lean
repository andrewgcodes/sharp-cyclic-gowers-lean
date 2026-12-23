import SharpGowersOverlapSide
import SharpGowersSignalDefs

/-! Phase-insensitive domination. The scalar argument only needs the
modulus of the integrand to be bounded by a product of eight amplitudes. -/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal ComplexConjugate Matrix
namespace Cyclic.Sharp.Signal
set_option autoImplicit false

variable {E : Type} [MeasurableSpace E] [AddCommGroup E] [MeasurableAdd₂ E]

variable {m : Measure E} {F : E → ℂ} {J : Integrand E} {B : Set E}


omit [MeasurableSpace E] [MeasurableAdd₂ E] in
theorem envelope_norm (F : E → ℂ) (z x : E) :
    ‖envelope F z x‖ = ‖F x‖ * ‖F (x+z)‖ := by
  rw [envelope,Complex.norm_real,Real.norm_of_nonneg (by positivity)]

omit [MeasurableSpace E] [MeasurableAdd₂ E] in
theorem corner_positive (F : E → ℂ) (z : E) (q : E × E) (x : E) :
    (↑‖Overlap.corners (envelope F z) (envelope F z) q x‖ : ℂ) =
      Overlap.corners (envelope F z) (envelope F z) q x := by
  simp only [Overlap.corners,norm_mul,Complex.norm_conj,envelope_norm]
  simp only [envelope, Complex.ofReal_mul, map_mul,Complex.conj_ofReal]

omit [MeasurableAdd₂ E] in
theorem positive_norm (F : E → ℂ) (z : E) (q : E × E) (m : Measure E) :
    (∫ x, ‖Overlap.corners (envelope F z) (envelope F z) q x‖ ∂m) =
      ‖Overlap.raw m (envelope F z) (envelope F z) q‖ := by
  let g := Overlap.corners (envelope F z) (envelope F z) q
  have he : (↑(∫ x, ‖g x‖ ∂m) : ℂ) = ∫ x, g x ∂m := by
    rw [← integral_complex_ofReal]
    exact integral_congr_ae (Eventually.of_forall (corner_positive _ _ _))
  unfold Overlap.raw
  rw [← he,Complex.norm_real,Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]

theorem SB_indicator (m : Measure E) (J : Integrand E) (hB : MeasurableSet B) (z : E) (q : E × E) :
    SB m J B z q = ∫ x, {x | x ∈ B ∧ x+z ∈ B}.indicator (J z q) x ∂m :=
  (integral_indicator (Restriction.overlap_set hB z)).symm

theorem envelope_SB (m : Measure E) (F : E → ℂ) (hB : MeasurableSet B) (z : E) (q : E × E) :
    Overlap.SB m (envelope F) B z q =
      Overlap.raw (m.restrict {x | x ∈ B ∧ x+z ∈ B}) (envelope F z) (envelope F z) q := by
  unfold Overlap.SB Overlap.raw
  rw [← integral_indicator (Restriction.overlap_set hB z)]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    by_cases h : x ∈ B ∧ x+z ∈ B <;> simp [Overlap.corners,Overlap.mask,Set.indicator,h]

namespace Frame
variable (h : Frame m F J)
include h

theorem dominated : Overlap.Dominated m F (envelope F) := by
  have hm := h.meas
  refine ⟨h.meas,h.one,h.integrable,h.mass,?_,fun z x => (envelope_norm F z x).le⟩
  unfold Function.uncurry envelope
  fun_prop

variable [SFinite m]

omit [MeasurableAdd₂ E] in
theorem meas_S : Measurable (Function.uncurry (S m J)) :=
  h.joint.stronglyMeasurable.integral_prod_right.measurable

theorem meas_SB (hB : MeasurableSet B) :
    Measurable (Function.uncurry (SB m J B)) := by
  let D := {p : (E × E × E) × E | p.2 ∈ B ∧ p.2+p.1.1 ∈ B}
  have hd : MeasurableSet D :=
    (measurable_snd hB).inter ((measurable_snd.add measurable_fst.fst) hB)
  have hm := StronglyMeasurable.integral_prod_right (ν := m) (f := fun q x =>
    D.indicator (fun p => J p.1.1 p.1.2 p.2) (q,x)) (h.joint.indicator hd).stronglyMeasurable
  have he : Function.uncurry (SB m J B) =
      fun q : E × E × E => ∫ x, D.indicator
        (fun p => J p.1.1 p.1.2 p.2) (q,x) ∂m := by
    funext q
    exact SB_indicator m J hB q.1 q.2
  rw [he]
  exact hm.measurable

variable [m.IsAddLeftInvariant]

omit [SFinite m] in
theorem corner_int (z : E) (q : E × E) :
    Integrable (Overlap.corners (envelope F z) (envelope F z) q) m :=
  Overlap.corners_integrable (h.dominated.kernel_int z)
    (h.dominated.kernel_meas z) (h.dominated.kernel_bound z) q

omit [SFinite m] in
theorem integrable_at (z : E) (q : E × E) : Integrable (J z q) m :=
  (h.corner_int z q).mono ((h.joint.comp
    ((measurable_const (a := (z,q))).prodMk (measurable_id (α := E)))).aestronglyMeasurable)
    (Eventually.of_forall (h.bound z q))

omit [SFinite m] in
theorem bound_S (z : E) (q : E × E) : ‖S m J z q‖ ≤ ‖Overlap.S m (envelope F) z q‖ := by
  apply le_trans (norm_integral_le_integral_norm _)
  exact (integral_mono (h.integrable_at z q).norm (h.corner_int z q).norm
    (h.bound z q)).trans_eq (positive_norm _ _ _ _)

omit [SFinite m] in
theorem bound_SB (hB : MeasurableSet B) (z : E) (q : E × E) :
    ‖SB m J B z q‖ ≤ ‖Overlap.SB m (envelope F) B z q‖ := by
  rw [envelope_SB _ _ hB]
  apply le_trans (norm_integral_le_integral_norm _)
  exact (integral_mono (h.integrable_at z q).restrict.norm
    (h.corner_int z q).restrict.norm (h.bound z q)).trans_eq (positive_norm _ _ _ _)

theorem S_int :
    Integrable (fun r : E × E × E => ‖S m J r.1 r.2‖^2) (m.prod (m.prod m)) := by
  apply h.dominated.S_total.1.mono' (h.meas_S.norm.pow_const 2).aestronglyMeasurable
  refine Eventually.of_forall fun r => ?_
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (h.bound_S _ _) _

theorem SB_int (hB : MeasurableSet B) :
    Integrable (fun r : E × E × E => ‖SB m J B r.1 r.2‖^2) (m.prod (m.prod m)) := by
  apply (h.dominated.SB_total hB).1.mono' ((h.meas_SB hB).norm.pow_const 2).aestronglyMeasurable
  refine Eventually.of_forall fun r => ?_
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (h.bound_SB hB _ _) _

theorem pair_integrable (hB : MeasurableSet B) :
    Integrable (Function.uncurry fun z q => SB m J B z q * conj (S m J z q)) (m.prod (m.prod m)) :=
  Overlap.cross_int_of_sq (h.meas_SB hB) h.meas_S (h.SB_int hB) h.S_int

theorem pairing_eq_shared (hB : MeasurableSet B) :
    pairing m J B = ∫ u : E × E × E, SB m J B u.2.2 (u.1,u.2.1) *
      conj (S m J u.2.2 (u.1,u.2.1)) ∂m.prod (m.prod m) := by
  have hi := h.pair_integrable hB
  rw [pairing,integral_integral_swap hi]
  let f := fun r : (E × E) × E => SB m J B r.2 r.1 * conj (S m J r.2 r.1)
  have hf : Integrable f ((m.prod m).prod m) := hi.swap
  rw [← integral_prod f hf]
  exact (measurePreserving_prodAssoc (μa := m) (μb := m) (μc := m)).integral_comp
    MeasurableEquiv.prodAssoc.measurableEmbedding
    (fun u => SB m J B u.2.2 (u.1,u.2.1) * conj (S m J u.2.2 (u.1,u.2.1)))

end Frame
#print axioms Frame.pairing_eq_shared
end Cyclic.Sharp.Signal
