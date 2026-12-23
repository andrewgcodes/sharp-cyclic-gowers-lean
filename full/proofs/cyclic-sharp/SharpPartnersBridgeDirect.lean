import SharpPartnersBridge
import SharpPartnersBridgeQuadratic

noncomputable section
open MeasureTheory Filter Topology Finset
open scoped Classical ENNReal ComplexConjugate Matrix
namespace Cyclic.Sharp.Lifted
open Euclid (Three Four)
open Cyclic.Sharp.Star (Param law)
set_option autoImplicit false
variable {d m : ℕ} {M : Mat d m} {P : Z d → Cover d m → ℝ} {Q : Cover d m → ℂ}
  {B : Set (Ext M)} {T : Param (Ext M) → ℂ} {δ : ℝ}


theorem Data.raw4_swap (h : Data M P Q) (x a b z w : Ext M) :
    raw4 Q (x,a,b,z,w) = J Q w (a,b) x * conj (J Q w (a,b) (x+z)) := by
  rw [← h.raw4_split,fourth,fourth,swap_delta (Ext.sectionRep w) (Ext.sectionRep z)]

theorem Data.raw4_unit (h : Data M P Q) :
    (∫ z, raw4 Q z ∂law (Ext.μ M)).re ≤ 1 := by
  have hp := Star.base_power h.value_meas h.frame.one h.square_base
  have hb := Star.integral_le_one hp hp.bound_ok
  exact (Complex.re_le_norm _).trans ((norm_integral_le_integral_norm _).trans
    ((integral_mono h.raw4_integrable.norm hb.1 h.raw4_bound).trans hb.2))

/-- Direct signed pairing for polynomially twisted sections. Only
periodicity of their third derivatives is used in the two reflections. -/
theorem Data.direct_pairing (h : Data M P Q) (hB : MeasurableSet B) (hδ : 0 ≤ δ)
    (hl : δ ≤ Star.signed (Ext.μ M) (raw4 Q) B) :
    δ^2 ≤ (Signal.pairing (Ext.μ M) (J Q) B).re := by
  have ht := Reflect.reflection_cross h.frame hB h.raw4_integrable h.raw4_swap δ
  rw [h.edge_pairing hB] at ht
  linarith only [ht,mul_le_mul_of_nonneg_left hl hδ,
    mul_le_mul_of_nonneg_left h.raw4_unit (sq_nonneg δ)]

#print axioms Data.direct_pairing

end Cyclic.Sharp.Lifted
end
