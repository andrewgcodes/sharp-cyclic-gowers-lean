import SharpDescentFibreApply
import SharpShortSpectrum
import SharpGowersSpectrum

/-! The corrected family obeys the hypotheses of the noncompact square
theorem. Its single low-rank set works for all annihilating subtori. -/
noncomputable section
namespace Cyclic.Sharp.Lifted
open MeasureTheory UnitAddTorus Finset
open scoped Matrix
set_option autoImplicit false

variable {d m t : ℕ} {M : Mat d m} {P : Z d → Cover d m → ℝ}
    {Q : Cover d m → ℂ} {v : Torus t → Cover d m} {b : Torus t → Cover d m → ℝ}

lemma Radial.fibreSpectrum (h : Radial M P Q v) (hg : Gauge M Q v b) (hQ : FibreBound M Q) :
    Fibre.Spectrum M (correctedK M Q v b) := by
  constructor
  · rw [h.spec_corrected hg]
    exact h.spectrum_nonneg
  · rw [h.spec_corrected hg]
    exact h.joint_mass hQ
  · intro s j hj q k hk
    rw [h.spec_corrected hg,h.avgS_corrected hg]
    exact h.average_ge q j hj k hk

theorem radial_rank : RadialRank := by
  obtain ⟨C,hC,hc⟩ := Fibre.rank_statement
  refine ⟨C,hC,?_⟩
  intro d m t n M P Q v b h hg hQ hn he
  have hr : eps n ≤ ∫ q, ∑' k, (Fibre.spec M (correctedK M Q v b) q k)^2
      ∂(Ext.μ M).prod (Ext.μ M) := by
    rw [h.spec_corrected hg,h.squares]
    exact he
  obtain ⟨W,hw,ha⟩ := hc M _ (h.fibreData hg hQ) hn (h.fibreSpectrum hg hQ) hr
  refine ⟨W,hw,?_⟩
  intro s j hj hk
  obtain ⟨h₁,h₂⟩ := ha j hj hk
  refine ⟨?_,h₂⟩
  simpa only [h.avgS_corrected hg] using h₁

#print axioms Radial.fibreSpectrum
#print axioms radial_rank

end Cyclic.Sharp.Lifted
