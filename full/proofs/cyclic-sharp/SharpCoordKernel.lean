import SharpCoordExp
import SharpCoordLinear
import SharpControlKernelLattice

/-! Intrinsic dimension of a real kernel. Its logarithm is a real
subspace whose codimension is the dimension of the image of the
derivative. This gives the same dimension bound for the real quotient. -/
noncomputable section
namespace Cyclic.Sharp.Transfer
open Coord Module
open scoped ContDiff
set_option autoImplicit false
variable {d e D : ℕ} {G : Model d} {J : Model e} {φ : Vec d → Vec e} {P : Vec d → Prop}

theorem codim_ker_le (L : Vec d →ₗ[ℝ] Vec e) :
    finrank ℝ (Vec d ⧸ L.ker) ≤ e := by
  rw [L.quotKerEquivRange.finrank_eq]
  exact L.range.finrank_le.trans_eq (by simp [Vec])

namespace Filtered
variable (h : Filtered G J φ)
include h

theorem linearize_deriv (hc : Continuous φ) :
    ∃ L : Vec d →L[ℝ] Vec e, (∀ x, J.log (φ x) = L (G.log x)) ∧
      HasFDerivAt φ L 0 ∧ ContDiff ℝ ∞ φ := by
  obtain ⟨L,hL⟩ := h.linearize hc
  let A : Vec d →L[ℝ] Vec e := ⟨L,L.continuous_of_finiteDimensional⟩
  have he : φ = J.exp ∘ A ∘ G.log := by
    funext x
    exact (J.exp_log _).symm.trans (congrArg J.exp (hL x))
  refine ⟨A,hL,?_,?_⟩
  · have ha : HasFDerivAt (A ∘ G.log) A 0 := (A.hasFDerivAt).comp 0 G.log_deriv
    have hj : HasFDerivAt J.exp (ContinuousLinearMap.id ℝ _) ((A ∘ G.log) 0) := by
      simpa using J.exp_deriv
    rw [he]
    exact hj.comp 0 ha
  · rw [he]
    exact J.smooth_exp.comp (A.contDiff.comp G.smooth_log)

theorem log_map (hc : Continuous φ) (x : Vec d) :
    J.log (φ x) = fderiv ℝ φ 0 (G.log x) := by
  obtain ⟨L,hL,hd,_⟩ := h.linearize_deriv hc
  rw [hd.fderiv,hL]

theorem exp_map (hc : Continuous φ) (x : Vec d) :
    φ (G.exp x) = J.exp (fderiv ℝ φ 0 x) := by
  apply J.log_injective
  rw [h.log_map hc,G.log_exp,J.log_exp]

theorem kernel_log_iff (hc : Continuous φ) (x : Vec d) :
    φ x = 0 ↔ G.log x ∈ (fderiv ℝ φ 0).ker := by
  change φ x = 0 ↔ fderiv ℝ φ 0 (G.log x) = 0
  rw [← h.log_map hc]
  exact ⟨fun h => by rw [h,J.log_zero],fun h => J.log_injective (h.trans J.log_zero.symm)⟩

theorem realKernel_exp_iff (hc : Continuous φ) (x : Vec d) :
    G.ofVec (G.exp x) ∈ h.realKernel ↔ x ∈ (fderiv ℝ φ 0).ker := by
  rw [h.mem_realKernel,h.kernel_log_iff hc,G.log_exp]

end Filtered

namespace KernelModel
variable (h : KernelModel G P D)
include h

theorem geometry :
    ∃ W : Submodule ℝ (Vec d), finrank ℝ (Vec d ⧸ W) ≤ D ∧
      (∀ x, P x ↔ G.log x ∈ W) ∧
      G.exp '' (W : Set (Vec d)) = {x | P x} ∧ IsConnected {x | P x} := by
  obtain ⟨e,he,J,_,_,φ,hφ,hc,_,_,hk⟩ := h
  obtain ⟨L,_,hL,hW⟩ := hφ.kernel_chart hc
  refine ⟨L.ker,(codim_ker_le L).trans he,fun x => (hk x).symm.trans (hL x),?_⟩
  rw [show {x | P x} = {x | φ x = 0} from Set.ext fun x => (hk x).symm]
  exact ⟨hW,hφ.kernel_connected hc⟩

theorem subspace :
    ∃ W : Submodule ℝ (Vec d), d ≤ finrank ℝ W + D ∧
      (∀ u, P (G.exp u) ↔ u ∈ W) ∧ G.log '' {x | P x} = (W : Set (Vec d)) := by
  obtain ⟨W,hD,hW,_,_⟩ := h.geometry
  have hd := W.finrank_quotient_add_finrank
  rw [show finrank ℝ (Vec d) = d by simp [Vec]] at hd
  refine ⟨W,by omega,fun u => by rw [hW,G.log_exp],?_⟩
  ext u
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (hW x).mp hx
  exact fun hu => ⟨G.exp u,(hW _).mpr (by rwa [G.log_exp]),G.log_exp u⟩

end KernelModel
#print axioms Filtered.linearize_deriv
#print axioms Filtered.realKernel_exp_iff
#print axioms KernelModel.geometry
#print axioms KernelModel.subspace
end Cyclic.Sharp.Transfer
