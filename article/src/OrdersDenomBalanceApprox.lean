import SharpDescentBalanceApprox
import OrdersDescentTorusAction

/-! Uniform approximation of a continuous readout by finitely many
of its central Fourier modes. The kernel used for approximation is
shared by all points, so no regularity beyond continuity is needed. -/

noncomputable section
namespace Cyclic.Orders.Nil
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {d e p : ℕ} {G : Model d} {H : Model e}

open Sharp (Torus Z)
open Sharp.Balance (component weighted_integrable component_approx)
open UnitAddTorus

namespace Central
variable {t : ℕ} (A : Central G t) (F : G.Readout)

def orbitRead : C(Torus t,G.Readout) :=
  ContinuousMap.curry
    (⟨fun p => F (A.act p.1 p.2),F.continuous.comp A.cont⟩ : C(Torus t × G.Space,ℂ))

lemma orbitRead_zero : A.orbitRead F 0 = F :=
  ContinuousMap.ext fun x => congrArg F (A.zero x)

lemma component_eq (m : Z t) : component (A.orbitRead F) m = A.mode F (-m) := by
  apply ContinuousMap.ext
  intro x
  rw [component,ContinuousMap.integral_apply
    (weighted_integrable (A.orbitRead F) (mFourier m).continuous),
    mode_apply,Sharp.coeff_integral,neg_neg]
  rfl

theorem approx_modes_dist (ε : ℝ) (hε : 0 < ε) :
    ∃ (S : Finset (Z t)) (c : Z t → ℂ), dist F (∑ χ ∈ S, c χ • A.mode F χ) ≤ ε := by
  obtain ⟨W,c,h⟩ := component_approx (A.orbitRead F) hε
  rw [A.orbitRead_zero] at h
  refine ⟨W.image Neg.neg,fun χ => c (-χ),?_⟩
  rw [Finset.sum_image (neg_injective.injOn)]
  simpa only [A.component_eq,neg_neg] using h

theorem approx_modes (ε : ℝ) (hε : 0 < ε) :
    ∃ (S : Finset (Z t)) (c : Z t → ℂ),
      ∀ x, ‖F x - ∑ χ ∈ S, c χ * A.mode F χ x‖ ≤ ε := by
  obtain ⟨S,c,he⟩ := A.approx_modes_dist F ε hε
  refine ⟨S,c,fun x => ?_⟩
  have h := (ContinuousMap.dist_apply_le_dist x).trans he
  simpa only [dist_eq_norm_sub,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul] using h

end Central

namespace Balance

theorem approx_modes (G : Model d) (F : G.Readout) (ε : ℝ) (hε : 0 < ε) :
    ∃ (S : Finset (Z d)) (c : Z d → ℂ),
      ∀ x, ‖F x - ∑ χ ∈ S, c χ * G.topAction.mode F χ x‖ ≤ ε :=
  G.topAction.approx_modes F ε hε

#print axioms Central.approx_modes_dist
#print axioms approx_modes
end Balance
end Cyclic.Orders.Nil
end
