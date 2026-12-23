import SharpDescentFibreRank
import SharpGowersRadical
import SharpShortSpectrumMass

/-! Compatibility with the corrected derivative on the radical.
Both the Fourier coefficients and the restricted square averages are
unchanged by passing to this gauge. -/
noncomputable section
namespace Cyclic.Sharp.Lifted
open MeasureTheory UnitAddTorus Finset
open scoped Matrix
set_option autoImplicit false

variable {d m t s : ℕ} {M : Mat d m} {P : Z d → Cover d m → ℝ}
    {Q : Cover d m → ℂ} {v : Torus t → Cover d m} {b : Torus t → Cover d m → ℝ}

namespace Radial
variable (h : Radial M P Q v)
include h

lemma spec_corrected (hg : Gauge M Q v b) :
    Fibre.spec M (correctedK M Q v b) = spectrum M Q v := by
  funext q k
  simp only [Fibre.spec,spectrum,h.S_eq hg]

lemma avgS_corrected (hg : Gauge M Q v b) (j : Torus s →+ Torus t) (q : Ext M × Ext M) :
    Fibre.avgS M (correctedK M Q v b) j q = (∫ z, row M Q v (j z) q ∂haar s).re := by
  simp only [Fibre.avgS,h.S_eq hg]

lemma moment_corrected (hg : Gauge M Q v b) (hQ : FibreBound M Q) (j : Torus s →+ Torus t)
    (hj : Measurable j) :
    (∫ q, (∫ z, row M Q v (j z) q ∂haar s).re ∂(Ext.μ M).prod (Ext.μ M)) =
    Fibre.moment M (correctedK M Q v b) j := by
  simp_rw [← h.avgS_corrected hg]
  exact (h.fibreData hg hQ).avgS_eq_moment hj

end Radial

def RadialRank : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ {d m t n : ℕ} {M : Mat d m} {P : Z d → Cover d m → ℝ}
    {Q : Cover d m → ℂ} {v : Torus t → Cover d m} {b : Torus t → Cover d m → ℝ},
    Radial M P Q v → Gauge M Q v b → FibreBound M Q → 2 ≤ n →
    eps n ≤ (∫ z, ∫ q, ‖Signal.S (Ext.μ M) (J Q) (Ext.lift M (v z)) q‖^2
      ∂(Ext.μ M).prod (Ext.μ M) ∂haar t) →
    ∃ W : Finset (Z t), rank W ≤ C*n^2 ∧
      ∀ {s : ℕ} (j : Torus s →+ Torus t), Measurable j → Fibre.kills W j →
        eps (C*n) ≤ (∫ q, (∫ z, row M Q v (j z) q ∂haar s).re ∂(Ext.μ M).prod (Ext.μ M)) ∧
        eps (C*n) ≤ (∫ z, ∫ ξ, ‖Ext.hat (correctedK M Q v b (j z)) ξ‖^4 ∂Ext.μ Mᵀ ∂haar s)

#print axioms Radial.spec_corrected
#print axioms Radial.moment_corrected

end Cyclic.Sharp.Lifted
