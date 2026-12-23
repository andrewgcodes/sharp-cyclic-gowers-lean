import SharpPartnersBridgeSplit
import SharpGowersSignal

noncomputable section
open MeasureTheory Filter Topology Finset
open scoped Classical ENNReal ComplexConjugate Matrix
namespace Cyclic.Sharp.Reflect
open Euclid (Three Four)
open Cyclic.Sharp.Star (Param law)
set_option autoImplicit false
variable {G : Type} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G]
  {m : Measure G} [SFinite m] [m.IsAddLeftInvariant]
  {p : G → ℝ} {f : G → ℂ} {T : Param G → ℂ} {F : Family G}

variable {J : Signal.Integrand G} {t : Four G → ℂ} {B : Set G} {δ : ℝ}

theorem edge_pairing (hT : Phase T) (ht : Factor T 3 t) (hF : Signal.Frame m f J)
    (he : ∀ z h k x, J z (h,k) x = part 3 t (same f) x (h,k,z)) (hB : MeasurableSet B) :
    (∫ z in edge B 2, integrand T (same f) z ∂law m) = Signal.pairing m J B :=
  (edge_shared hT ht hF he hB).trans (hF.pairing_eq_shared hB).symm

theorem signed_pairing (hT : Phase T) (ht : Factor T 3 t) (hF : Signal.Frame m f J)
    (he : ∀ z h k x, J z (h,k) x = part 3 t (same f) x (h,k,z)) (hB : MeasurableSet B)
    (hδ : 0 ≤ δ) (hl : δ ≤ Star.signed m (integrand T (same f)) B) :
    δ^2 ≤ (Signal.pairing m J B).re := by
  have hs : Star.Base m (Star.square f) :=
    ⟨hF.meas.norm.pow_const _,fun _ => sq_nonneg _,hF.integrable,hF.mass⟩
  rw [← edge_pairing hT ht hF he hB]
  exact (consequences hT hF.meas hF.one hs hB hδ hl).2 _

omit [MeasurableNeg G] in
theorem edge_pairing_of_split {Φ : Param G → ℂ} (h : Signal.Frame m f J) (hB : MeasurableSet B)
    (hi : Integrable Φ (law m))
    (he : ∀ x h k z a, Φ (x,h,k,z,a) = J z (h,k) x * conj (J z (h,k) (x+a))) :
    (∫ u in edge B 2, Φ u ∂law m) = Signal.pairing m J B :=
  (pairing_shared h hB hi he).trans (h.pairing_eq_shared hB).symm

#print axioms edge_pairing
#print axioms signed_pairing
#print axioms edge_pairing_of_split

end Cyclic.Sharp.Reflect
end
