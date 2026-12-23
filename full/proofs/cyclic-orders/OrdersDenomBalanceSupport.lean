import OrdersDenomBalance

/-! The full-coordinate torus action has redundant directions. A
frequency using any coordinate below the top annihilates its mode. -/

noncomputable section
namespace Cyclic.Orders.Nil
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {d e p : ℕ} {G : Model d} {H : Model e}

namespace Balance
open Sharp (Z Ext)
open Sharp.Vertical (pairing mFourier_torus)
open UnitAddTorus

theorem mode_vanish (G : Model d) (F : G.Readout) (χ : Z d) (i : Fin d)
    (hi : G.w i < G.step) (hne : χ i ≠ 0) : G.topAction.mode F χ = 0 := by
  let a := (2 * (χ i:ℝ))⁻¹
  have h0 : G.topPart (axis i a) = 0 := by
    funext j
    by_cases hj : j = i
    · simp [Model.topPart,hj,hi]
    simp [Model.topPart,axis,hj]
  have hv : pairing χ (axis i a) = 1/2 := by
    have hp : (χ i:ℝ) ≠ 0 := by exact_mod_cast hne
    simp [pairing,axis,mul_ite,a]
    field_simp
  have hp : mFourier χ (Ext.torus (axis i a)) = -1 := by
    rw [mFourier_torus,hv,Gowers.e,← Complex.exp_pi_mul_I]
    congr 1
    push_cast
    ring
  apply ContinuousMap.ext
  intro y
  have he := Central.ofLift_mode G.topLift F χ (axis i a) y
  change G.topAction.mode F χ (G.leftAction (G.topPart (axis i a)) y) =
    mFourier χ (Ext.torus (axis i a)) * G.topAction.mode F χ y at he
  rw [h0,G.action_zero,hp,neg_one_mul] at he
  have hh : (2:ℂ)*G.topAction.mode F χ y = 0 := by rw [two_mul,← sub_neg_eq_add,← he,sub_self]
  exact (mul_eq_zero.mp hh).resolve_left (by norm_num)

#print axioms mode_vanish
end Balance
end Cyclic.Orders.Nil
end
