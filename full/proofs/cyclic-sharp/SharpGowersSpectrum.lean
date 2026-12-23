import SharpGowersSpectrumMass
import SharpGowersRadical
import SharpGowersSignalScalar

/-! Parseval on the radical and nonnegative averages over all subtori. -/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal ComplexConjugate Matrix
namespace Cyclic.Sharp.Lifted
set_option autoImplicit false

variable {d m : ℕ}
variable {t : ℕ} {M : Mat d m} {P : Z d → Cover d m → ℝ} {Q : Cover d m → ℂ}
variable {v : Torus t → Cover d m} {b : Torus t → Cover d m → ℝ}
open Gowers (delta)
open UnitAddTorus

open scoped Classical
theorem measurable_col {X : Type} [MeasurableSpace X] {f : Torus t → X → ℂ}
    (hm : Measurable (Function.uncurry f)) (q : X) : Measurable (fun z => f z q) :=
  hm.comp (measurable_id.prodMk measurable_const)

namespace Radial
variable (h : Radial M P Q v)
include h


theorem average {r : ℕ} (q : Ext M × Ext M) (τ : Torus r →+ Torus t) (hτ : Measurable τ) :
    0 ≤ (∫ x, row M Q v (τ x) q ∂haar r).re := by
  have he := average_series (h.spectrum_nonneg q) (h.summable q) (h.series q) τ hτ
  rw [← he.tsum_eq]
  exact tsum_nonneg fun k => ite_nonneg (h.spectrum_nonneg q k) le_rfl

theorem average_ge {r : ℕ} (q : Ext M × Ext M) (τ : Torus r →+ Torus t) (hτ : Measurable τ)
    (k : Z t) (hk : ∀ x, mFourier k (τ x) = 1) :
    spectrum M Q v q k ≤ (∫ x, row M Q v (τ x) q ∂haar r).re := by
  have he := average_series (h.spectrum_nonneg q) (h.summable q) (h.series q) τ hτ
  have hl := he.summable.le_tsum k (fun i _ => ite_nonneg (h.spectrum_nonneg q i) le_rfl)
  rwa [he.tsum_eq, if_pos hk] at hl

theorem row_bound (q : Ext M × Ext M) (z : Torus t) : ‖row M Q v z q‖ ≤ 1 := by
  rw [← (h.series q z).tsum_eq]
  apply le_trans (norm_tsum_le_tsum_norm (h.series q z).summable.norm)
  simp only [norm_mul,Twist.m_norm,mul_one,Complex.norm_real,
    Real.norm_of_nonneg (h.spectrum_nonneg q _),(h.spectrum_mass q).tsum_eq]
  apply le_trans _ h.mass
  exact integral_mono (h.shell_integrable q) h.integrable
    (fun x => pow_le_pow_left₀ (norm_nonneg _) (h.square_bound q (Ext.sectionRep x)) _)

theorem square_sum (q : Ext M × Ext M) :
    HasSum (fun k => (spectrum M Q v q k)^2)
      (∫ z, ‖Signal.S (Ext.μ M) (J Q) (Ext.lift M (v z)) q‖^2 ∂haar t) := by
  have hm : Measurable (fun z => row M Q v z q) :=
    measurable_col h.row_measurable q
  have hf : MemLp (fun z => row M Q v z q) 2 (haar t) :=
    MemLp.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall (h.row_bound q))
  have he := torus_parseval hf
  simp only [h.coeff, Complex.norm_real,Real.norm_eq_abs,sq_abs,h.S_norm] at he
  exact he

theorem squares :
    (∫ q, ∑' k, (spectrum M Q v q k)^2 ∂(Ext.μ M).prod (Ext.μ M)) =
      ∫ z, ∫ q, ‖Signal.S (Ext.μ M) (J Q) (Ext.lift M (v z)) q‖^2
        ∂(Ext.μ M).prod (Ext.μ M) ∂haar t := by
  have he := (h.toData.frame.swap (ν := haar t) h.lift_meas).2
  simp only [Signal.rms_sq] at he
  simp only [fun q => (h.square_sum q).tsum_eq]
  exact he.symm

end Radial
#print axioms Radial.series
#print axioms Radial.average
#print axioms Radial.average_ge
#print axioms Radial.squares
end Cyclic.Sharp.Lifted
