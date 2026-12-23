import SharpShortSpectrumMass
import SharpGowersSpectrumMass

/-! Simultaneous summation over the two displacement labels and the
torus spectrum of the lifted second derivative. -/
noncomputable section
namespace Cyclic.Sharp.Lifted
open MeasureTheory Finset
open scoped Classical ENNReal Matrix ComplexConjugate
set_option autoImplicit false
variable {d m t n : ℕ} {M : Mat d m} {P : Z d → Cover d m → ℝ}
    {Q : Cover d m → ℂ} {v : Torus t → Cover d m}

theorem Radial.joint_mass (h : Radial M P Q v) (hf : FibreBound M Q) (a : TorusPair d) :
    Summable (fun i : (Z m × Z m) × Z t => spectrum M Q v (Fibre.qa M a i.1) i.2) ∧
      (∑' i : (Z m × Z m) × Z t, spectrum M Q v (Fibre.qa M a i.1) i.2) ≤ 1 :=
  h.toData.joint_mass_of_hasSum hf (spectrum M Q v) h.spectrum_nonneg h.spectrum_mass a

#print axioms Radial.joint_mass
end Cyclic.Sharp.Lifted
end
