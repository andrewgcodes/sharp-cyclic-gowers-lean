import OrdersCoordNearFour
import OrdersLayersNearFourGateBridge

/-! Unconditional geometric conversion of bounded integral lifts to
a single descriptor. No bound on the readout coefficients enters. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Gate
set_option autoImplicit false

theorem axis_capture (b A : ℕ) (hb : 1 ≤ b) (ha : 1 ≤ A) : CaptureTheorem b A :=
  capture_of_matching b A hb ha matching

#print axioms axis_capture
end Cyclic.Orders.NearFour.Gate
end
