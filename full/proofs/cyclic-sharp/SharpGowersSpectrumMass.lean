import SharpGowersSpectrumAverage
import SharpGowersSpectrumRows

/-! Recover all Fourier coefficients of each three-face row and sum their masses. -/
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

theorem coeff_flipped {X : Type} [MeasurableSpace X] {g : Torus t → X → ℂ}
    (hg : Measurable (Function.uncurry g)) (k : Z t) :
    Measurable (fun x => (mFourierCoeff (fun z => g z x) k).re) := by
  have he : Measurable (Function.uncurry (fun (x : X) z => g z x)) :=
    hg.comp measurable_swap
  exact Complex.continuous_re.measurable.comp (measurable_coeff he k)

namespace Radial
variable (h : Radial M P Q v)
include h


theorem packet_mean_int (q : Ext M × Ext M) :
    Integrable (fun x => ∫ y, ‖packet Q v q x y‖^2 ∂haar t) (Ext.μ M) :=
  (h.packet_int q (r := fun y => y) measurable_id).integral_prod_left

theorem mean_mass (q : Ext M × Ext M) :
    HasSum (meanWeight (Ext.μ M) (packet Q v q)) (∫ x, shell Q q x ∂Ext.μ M) := by
  rw [← h.packet_total q]
  exact meanWeight_sum (h.packet_meas q) (h.packet_unit q) (h.packet_mean_int q)

theorem mean_series (q : Ext M × Ext M) (z : Torus t) :
    HasSum (fun k => (meanWeight (Ext.μ M) (packet Q v q) k : ℂ) * mFourier k z)
      (row M Q v z q) := by
  rw [← h.row_mean q z]
  exact meanWeight_series (h.packet_meas q) (h.packet_unit q) (h.packet_mean_int q) z

theorem raw_coeff (q : Ext M × Ext M) (k : Z t) :
    mFourierCoeff (fun z => row M Q v z q) k = ↑(meanWeight (Ext.μ M) (packet Q v q) k) :=
  series_coefficient (meanWeight_nonneg _ _) (h.mean_mass q).summable (h.mean_series q) k

theorem spectrum_eq (q : Ext M × Ext M) :
    spectrum M Q v q = meanWeight (Ext.μ M) (packet Q v q) := by
  funext k
  rw [spectrum,h.raw_coeff,Complex.ofReal_re]

theorem spectrum_mass (q : Ext M × Ext M) :
    HasSum (spectrum M Q v q) (∫ x, ‖square Q q (Ext.sectionRep x)‖^2 ∂Ext.μ M) := by
  rw [h.spectrum_eq]
  exact h.mean_mass q

theorem spectrum_nonneg (q : Ext M × Ext M) (k : Z t) : 0 ≤ spectrum M Q v q k := by
  rw [h.spectrum_eq]
  exact meanWeight_nonneg _ _ _

theorem summable (q : Ext M × Ext M) : Summable (spectrum M Q v q) :=
  (h.spectrum_mass q).summable

theorem series (q : Ext M × Ext M) (z : Torus t) :
    HasSum (fun k => (spectrum M Q v q k : ℂ) * mFourier k z) (row M Q v z q) := by
  rw [h.spectrum_eq]
  exact h.mean_series q z

theorem coeff (q : Ext M × Ext M) (k : Z t) :
    mFourierCoeff (fun z => row M Q v z q) k = ↑(spectrum M Q v q k) := by
  rw [h.spectrum_eq,h.raw_coeff]

theorem spectrum_measurable (k : Z t) : Measurable (fun q => spectrum M Q v q k) := by
  exact coeff_flipped h.row_measurable k

end Radial
#print axioms Radial.spectrum_mass
#print axioms Radial.coeff
#print axioms Radial.spectrum_measurable
end Cyclic.Sharp.Lifted
