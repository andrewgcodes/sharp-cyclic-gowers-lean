import SharpControlKernelSigma
import SharpCoordLinear

/-!
# Rational kernels and geometric factors

The unit-axis rationality condition suffices for the actual intersection
lattice to be cocompact in the connected kernel. The quotient by the
projected lattice realizes precisely the factor used in the Haar projection.
-/
noncomputable section
namespace Cyclic.Sharp.Transfer
open Coord
set_option autoImplicit false
variable {d e D : ℕ} {G : Model d} {J : Model e} {φ : Vec d → Vec e}
  {P : Vec d → Prop}

theorem Filtered.rational (h : Filtered G J φ) (hc : Continuous φ)
    (hq : ∀ i, RatVec (φ (axis i 1))) :
    IsClosed (h.realKernel : Set G.Point) ∧ IsConnected (h.realKernel : Set G.Point) ∧
    h.realKernel.Normal ∧ CompactSpace (h.realKernel ⧸ G.lattice.comap h.realKernel.subtype) :=
  ⟨h.realKernel_closed hc,h.kernel_connected hc,h.realKernel_normal,
    h.kernel_cocompact hc (h.scaledAxes hq)⟩

theorem KernelModel.rational (h : KernelModel G P D) :
    ∃ K : Subgroup G.Point, (∀ x, G.ofVec x ∈ K ↔ P x) ∧ IsClosed (K : Set G.Point) ∧
      IsConnected (K : Set G.Point) ∧ K.Normal ∧
      CompactSpace (K ⧸ G.lattice.comap K.subtype) := by
  obtain ⟨_,_,_,_,_,_,hφ,hc,hq,_,hk⟩ := h
  exact ⟨hφ.realKernel,fun x => (hφ.mem_realKernel x).trans (hk x),hφ.rational hc hq⟩

#print axioms Filtered.rational
#print axioms KernelModel.rational
end Cyclic.Sharp.Transfer
