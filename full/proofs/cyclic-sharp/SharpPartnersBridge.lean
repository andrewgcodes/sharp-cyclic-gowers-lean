import SharpPartnersBridgeLifted
import SharpGowersSectionPhase

noncomputable section
open MeasureTheory Filter Topology Finset
open scoped Classical ENNReal ComplexConjugate Matrix
namespace Cyclic.Sharp.Lifted
open Euclid (Three Four)
open Cyclic.Sharp.Star (Param law)
set_option autoImplicit false
variable {d m : ℕ} {M : Mat d m} {P : Z d → Cover d m → ℝ} {Q : Cover d m → ℂ}
  {B : Set (Ext M)} {T : Param (Ext M) → ℂ} {δ : ℝ}


theorem Data.raw4_split (hv : Data M P Q) (x h k z a : Ext M) :
    raw4 Q (x,h,k,z,a) = J Q z (h,k) x * conj (J Q z (h,k) (x+a)) := by
  obtain ⟨n,hn⟩ := same_lift (M := M) (x := Ext.sectionRep x + Ext.sectionRep a)
    (y := Ext.sectionRep (x+a)) (by rw [map_add,Ext.lift_sectionRep,Ext.lift_sectionRep,
      Ext.lift_sectionRep])
  rw [fourth,Gowers.delta,hn,hv.periodic3]
  rfl

/-- Splitting along the fourth direction and masking the third step
at the two endpoints gives exactly the S_B against S pairing. -/
theorem Data.edge_pairing (hv : Data M P Q) (hB : MeasurableSet B) :
    (∫ z in Reflect.edge B 2, raw4 Q z ∂law (Ext.μ M)) =
      Signal.pairing (Ext.μ M) (J Q) B :=
  Reflect.edge_pairing_of_split hv.frame hB hv.raw4_integrable hv.raw4_split

theorem Data.signed_pairing (hv : Data M P Q) (hT : Reflect.Phase T)
    (he : ∀ z, raw4 Q z = Reflect.integrand T (Reflect.same (value M Q)) z)
    (hB : MeasurableSet B) (hδ : 0 ≤ δ)
    (hl : δ ≤ Star.signed (Ext.μ M) (raw4 Q) B) :
    δ^2 ≤ (Signal.pairing (Ext.μ M) (J Q) B).re := by
  rw [← hv.edge_pairing hB]
  rw [funext he] at hl ⊢
  exact (Reflect.consequences hT hv.value_meas hv.frame.one hv.square_base hB hδ hl).2 2

#print axioms Data.raw4_split
#print axioms Data.edge_pairing
#print axioms Data.signed_pairing

end Cyclic.Sharp.Lifted
end
