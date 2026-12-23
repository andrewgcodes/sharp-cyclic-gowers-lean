import OrdersDenomFrameColumns
import OrdersDenomFrameKernel
import SharpGowersTwistCube

/-! Exact transformation of one central Fourier component, in torus
coordinates and in ambient logarithmic coordinates. -/

noncomputable section
namespace Cyclic.Orders.Nil
open Module Finset Cyclic.Sharp.Vertical
open Cyclic.Sharp (Z Torus Ext)
open scoped Classical BigOperators
set_option autoImplicit false
variable {d r : ℕ} {G : Model d} {N : Submodule ℚ (VecQ d)}

namespace Frame
variable (A : Frame G N r) (F : G.Readout) (χ : Z r)

theorem mode_lift (x : Vec r) (y : G.Space) :
    A.mode F χ (G.leftAction (A.lift.toFun x) y) =
      Gowers.e (pairing χ x) * A.mode F χ y := by
  rw [mode,action,Central.ofLift_mode,Sharp.Twist.mFourier_dot]
  rfl

theorem mode_exp {z : Vec d} (hz : z ∈ realSpace N) (y : G.Space) :
    A.mode F χ (G.leftAction (G.exp z) y) =
      Gowers.e (A.βReal χ z) * A.mode F χ y := by
  rw [← A.range_real] at hz
  obtain ⟨x,rfl⟩ := hz
  rw [A.βReal_lift]
  exact A.mode_lift F χ x y

theorem mode_shift {x : Vec d} (hx : G.log x ∈ realSpace N) (y : G.Space) :
    A.mode F χ (G.leftAction x y) = Gowers.e (A.βReal χ (G.log x)) * A.mode F χ y := by
  simpa only [G.exp_log] using A.mode_exp F χ hx y

theorem mode_invariant : G.invariantBy (A.ker χ) (A.mode F χ) := by
  intro x hx y
  obtain ⟨hN,hβ⟩ := (A.mem_ker_real χ _).mp hx
  rw [A.mode_shift F χ hN,hβ,Sharp.Twist.phase_zero,one_mul]

theorem invariant_iff :
    G.invariantBy N F ↔ ∀ z y, F (A.action.act z y) = F y := by
  constructor
  · intro h z y
    obtain ⟨x,hx,he⟩ := A.act_left z
    rw [he,h x hx]
  intro h x hx y
  obtain ⟨z,hz⟩ := A.left_act x hx
  rw [← hz,h]

#print axioms mode_lift
#print axioms mode_exp
#print axioms mode_shift
#print axioms mode_invariant
#print axioms invariant_iff
end Frame
end Cyclic.Orders.Nil
end
