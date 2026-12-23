import SharpShortWaveField
import SharpShortThickAverage
import SharpGowersSpectrumAverage

/-! Bessel on the averaged torus section and integrability of its
Fourier powers on the possibly infinite-measure base. -/

noncomputable section
namespace Cyclic.Sharp.Vertical.Packet
open Coord MeasureTheory UnitAddTorus Finset
open scoped Classical
set_option autoImplicit false
variable {d N r s : ℕ} {G : Model d} {χ : Z (count G 3)} {f : Regular.Readout G}
  {U : Split (M G χ)} {p : Packet G f χ U N} {i : Primitive (count G 1) r}

namespace Energy

lemma bessel_average {F : Torus r → ℂ} (hm : Measurable F) (hb : ∀ t, ‖F t‖ ≤ 1)
    (W : Finset (Z r)) (j : Primitive r s) (hW : ∀ k ∈ W, ∀ t, mFourier k (j.torus t) = 1) :
    ∑ k ∈ W, ‖mFourierCoeff F k‖^2 ≤
      ∫ t, ‖∫ u, F (t + j.torus u) ∂haar s‖^2 ∂haar r := by
  let A := fun t => ∫ u, F (t + j.torus u) ∂haar s
  have hA : Measurable A := by
    have h : Measurable (fun z : Torus r × Torus s => F (z.1 + j.torus z.2)) :=
      hm.comp (measurable_fst.add (j.torus_measurable.comp measurable_snd))
    exact h.stronglyMeasurable.integral_prod_right'.measurable
  have ha (t) : ‖A t‖ ≤ 1 := by
    simpa using! norm_integral_le_of_norm_le_const (μ := haar s)
      (f := fun u => F (t + j.torus u)) (Filter.Eventually.of_forall fun u => hb _)
  have hl : MemLp A 2 (haar r) :=
    MemLp.of_bound hA.aestronglyMeasurable 1 (Filter.Eventually.of_forall ha)
  refine le_trans (le_of_eq ?_) (torus_bessel hl W)
  apply Finset.sum_congr rfl
  intro k hk
  exact congrArg (fun z : ℂ => ‖z‖^2)
    (Thick.haar_average_coeff hm hb j.torus_measurable k (hW k hk)).symm

lemma power_integrable {X : Type} [MeasurableSpace X] {m : Measure X}
    {F : X → Torus r → ℂ} (hF : Last.Field m F) (k : Z r) :
    Integrable (fun x => Last.power F x k) m := by
  apply hF.integrable.mono' ((Lifted.measurable_coeff hF.meas k).norm.pow_const 2).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro x
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h := Lifted.weight_sum hF.meas hF.unit x
  exact (h.summable.le_tsum k (fun l _ => sq_nonneg _)).trans_eq h.tsum_eq

lemma projected_zero (p : Packet G f χ U N) (i : Primitive (count G 1) r) (x : Extension G χ) :
    p.projected i (Ext.sectionRep x) = mFourierCoeff (p.track i x) 0 := by
  rw [coeff_integral,neg_zero,mFourier_zero]
  simp only [ContinuousMap.one_apply,one_mul]
  rfl

lemma projected_integrable (p : Packet G f χ U N) (i : Primitive (count G 1) r)
    (hf : ∀ x, ‖f x‖ ≤ 1) :
    Integrable (fun x => ‖p.projected i (Ext.sectionRep x)‖^2) (Ext.μ (M G χ)) := by
  simp_rw [projected_zero]
  exact power_integrable (p.track_field i hf) 0

#print axioms bessel_average
#print axioms projected_integrable
end Energy
end Cyclic.Sharp.Vertical.Packet
end
