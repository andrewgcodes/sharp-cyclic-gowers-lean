import SharpShortRestrictionFibres

/-! Restricting the third direction to the compact factor. The overlap
weight itself controls the loss, so no small-difference-set hypothesis
or truncation of the overlaps is required. -/

noncomputable section
namespace Cyclic.Sharp.Restriction
open MeasureTheory
open scoped Classical ENNReal
set_option autoImplicit false
variable {Y T : Type} [MeasurableSpace Y] [MeasurableSpace T]
variable {μ : Measure Y} {ν : Measure T} [SFinite μ] [IsProbabilityMeasure ν]

/-- Integrate a bounded horizontal majorant using the fibrewise maximum. -/
theorem fibre_majorant (S : Y × T → ℝ) (a : Y → ℝ) {M L R : ℝ}
    (ha : Measurable a) (hi : Integrable a μ) (hn : ∀ y, 0 ≤ a y) (hb : ∀ y, a y ≤ L)
    (ht : (∫ y, a y ∂μ) ≤ R) (hM : 0 ≤ M)
    (hsq : Integrable (fun z => S z ^ 2) (μ.prod ν))
    (hside : ∀ᵐ y ∂μ, (∫ t, S (y,t)^2 ∂ν) ≤ M) :
    Integrable (fun z => a z.1 * S z^2) (μ.prod ν) ∧
    (∫ z, a z.1 * S z^2 ∂μ.prod ν) ≤ R*M := by
  have hm : Measurable (fun z : Y × T => a z.1) := ha.comp measurable_fst
  have hw : Integrable (fun z => a z.1*S z^2) (μ.prod ν) := by
    apply hsq.bdd_mul (c := L) hm.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun z => by
      change ‖a z.1‖ ≤ L
      rw [Real.norm_eq_abs,abs_of_nonneg (hn _)]
      exact hb _
  refine ⟨hw,?_⟩
  rw [integral_prod _ hw]
  refine (integral_mono_ae hw.integral_prod_left (hi.mul_const M) ?_).trans ?_
  · filter_upwards [hside] with y hy
    change (∫ t, a y * S (y,t)^2 ∂ν) ≤ a y * M
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hy (hn _)
  · rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right ht hM

variable [AddCommGroup Y] [AddCommGroup T] [MeasurableAdd₂ Y] [MeasurableAdd₂ T]
variable [μ.IsAddLeftInvariant] [ν.IsAddLeftInvariant]
variable {B : Set (Y × T)} {ρ ε R : ℝ}

/-- The original horizontal level-set estimate also follows. Positive
thresholds give a finite-measure set containing the projection of
every shift whose overlap exceeds the threshold. -/
theorem superlevel {τ : ℝ} (hρ : 0 < ρ) (hτ : 0 < τ)
    (hB : MeasurableSet B) (hfin : (μ.prod ν) B ≠ ⊤) (hsize : (μ.prod ν).real B ≤ R)
    (hfib : ∀ᵐ y ∂μ, fibre ν B y = 0 ∨ ρ ≤ fibre ν B y) :
    let H := {y | ρ*τ ≤ corr μ (fibre ν B) y}
    MeasurableSet H ∧ μ H < ⊤ ∧ μ.real H ≤ R^2/(ρ*τ) ∧
      ∀ z, τ ≤ overlap (μ.prod ν) B z → z.1 ∈ H := by
  intro H
  obtain ⟨hi,he⟩ := fibre_integral hB hfin
  have hm := fibre_measurable ν hB
  have hn := fibre_nonneg ν B
  obtain ⟨ha,h⟩ := corr_integral hm hi hn
  have hp := mul_pos hρ hτ
  refine ⟨measurableSet_le measurable_const (corr_measurable μ hm), ha.measure_ge_lt_top hp,
    ?_,fun z hz => (mul_le_mul_of_nonneg_left hz hρ.le).trans (overlap_bound hB hfin hρ.le hfib z)⟩
  rw [le_div_iff₀ hp,mul_comm]
  have h' := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall (corr_nonneg μ hn)) ha (ρ*τ)
  rw [h,he] at h'
  exact h'.trans (pow_le_pow_left₀ measureReal_nonneg hsize _)

/-- General form allowing an arbitrary upper bound M for the fibre norms. -/
theorem restrict_le (S SB : Y × T → ℝ) {M : ℝ}
    (hR : 0 < R) (hρ : 0 < ρ) (hε : 0 < ε)
    (hB : MeasurableSet B) (hfin : (μ.prod ν) B ≠ ⊤) (hsize : (μ.prod ν).real B ≤ R)
    (hfib : ∀ᵐ y ∂μ, fibre ν B y = 0 ∨ ρ ≤ fibre ν B y)
    (hpos : ∀ᵐ z ∂μ.prod ν, 0 ≤ SB z)
    (hle : ∀ᵐ z ∂μ.prod ν, SB z ≤ overlap (μ.prod ν) B z)
    (hsq : Integrable (fun z => S z ^ 2) (μ.prod ν))
    (hc : ε ≤ ∫ z, SB z * S z ∂μ.prod ν)
    (hM : 0 ≤ M) (hside : ∀ᵐ y ∂μ, (∫ t, S (y,t)^2 ∂ν) ≤ M) :
    ρ * ε^2 / R^4 ≤ M := by
  obtain ⟨hb,hm⟩ := fibre_integral hB hfin
  have hm' := fibre_measurable ν hB
  have hn := fibre_nonneg ν B
  obtain ⟨ha,he⟩ := corr_integral hm' hb hn
  rw [hm] at he
  have hle' := pow_le_pow_left₀ measureReal_nonneg hsize 2
  have hbound (y) : corr μ (fibre ν B) y ≤ R :=
    (corr_le hb hn (fibre_le_one ν B) y).trans (hm.le.trans hsize)
  obtain ⟨hi,hv⟩ := fibre_majorant S (corr μ (fibre ν B)) (corr_measurable μ hm') ha
    (corr_nonneg μ hn) hbound (he.le.trans hle') hM hsq hside
  obtain ⟨ho,hmass⟩ := overlap_integral hB hfin
  refine weighted (μ.prod ν) S SB (overlap (μ.prod ν) B) (fun z => corr μ (fibre ν B) z.1)
    hR hρ hε hpos hle ?_ ho hi (hmass.le.trans hle') hv hc
  filter_upwards [hle] with z hz
  exact (mul_le_mul_of_nonneg_left hz hρ.le).trans (overlap_bound hB hfin hρ.le hfib z)

omit [SFinite μ] [IsProbabilityMeasure ν] [μ.IsAddLeftInvariant] [ν.IsAddLeftInvariant] in
theorem restrict (μ : Measure Y) (ν : Measure T) [SFinite μ] [IsProbabilityMeasure ν]
    [μ.IsAddLeftInvariant] [ν.IsAddLeftInvariant] (B : Set (Y × T)) (S SB : Y × T → ℝ)
    {R ρ ε : ℝ} (hR : 0 < R) (hρ : 0 < ρ) (hε : 0 < ε)
    (hB : MeasurableSet B) (hfin : (μ.prod ν) B ≠ ⊤) (hsize : (μ.prod ν).real B ≤ R)
    (hfib : ∀ᵐ y ∂μ, fibre ν B y = 0 ∨ ρ ≤ fibre ν B y)
    (_hSB : Measurable SB) (hpos : ∀ᵐ z ∂μ.prod ν, 0 ≤ SB z)
    (hle : ∀ᵐ z ∂μ.prod ν, SB z ≤ overlap (μ.prod ν) B z)
    (hsq : Integrable (fun z => S z ^ 2) (μ.prod ν))
    (hc : ε ≤ ∫ z, SB z * S z ∂μ.prod ν)
    (hside : ∀ᵐ y ∂μ, (∫ t, S (y,t)^2 ∂ν) ≤ ∫ t, S (0,t)^2 ∂ν) :
    ρ * ε^2 / R^4 ≤ ∫ t, S (0,t)^2 ∂ν :=
  restrict_le S SB hR hρ hε hB hfin hsize hfib hpos hle hsq hc
    (integral_nonneg (fun _ => sq_nonneg _)) hside

#print axioms fibre_majorant
#print axioms superlevel
#print axioms restrict_le
#print axioms restrict
end Cyclic.Sharp.Restriction
end
