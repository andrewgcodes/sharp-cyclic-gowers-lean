import SharpControlKernelFactor

/-! The measurable factor used to compute the projection mass is
precisely the pullback of the Borel sigma algebra on the quotient
by the connected kernel and the projected lattice. -/
noncomputable section
namespace Cyclic.Sharp.Transfer.Filtered
open Coord MeasureTheory
set_option autoImplicit false
variable {d e : ℕ} {G : Model d} {J : Model e} {φ : Vec d → Vec e}
  (h : Filtered G J φ) {P : Vec d → Prop}

attribute [local instance] realKernel_normal

lemma projected_closed (hc : Continuous φ) (hs : ScaledAxes φ) :
    IsClosed (h.projectedLattice : Set (G.Point ⧸ h.realKernel)) := by
  have := h.realKernel_closed hc
  have := h.projected_discrete hc hs
  exact Subgroup.isClosed_of_discrete

theorem projected_sigma (hc : Continuous φ) (hs : ScaledAxes φ)
    (he : ∀ x, φ x = 0 ↔ P x) :
    kernelSigma G P = MeasurableSpace.comap h.projectedFactor
      (borel ((G.Point ⧸ h.realKernel) ⧸ h.projectedLattice)) := by
  let _ : IsClosed (h.realKernel : Set G.Point) := h.realKernel_closed hc
  let _ : IsClosed (h.projectedLattice : Set (G.Point ⧸ h.realKernel)) := h.projected_closed hc hs
  let _ := h.projected_cocompact
  let _ := TopologicalSpace.metrizableSpaceMetric ((G.Point ⧸ h.realKernel) ⧸ h.projectedLattice)
  have hr : Represents G P h.projectedFactor := by
    refine ⟨h.projected_continuous,h.projected_surjective,fun x y => ?_⟩
    simp only [h.projected_eq,h.factor_fibers,he]
  exact hr.sigma

#print axioms projected_closed
#print axioms projected_sigma
end Cyclic.Sharp.Transfer.Filtered
