import OrdersGowersExactFour
import OrdersNearFourPairs
import OrdersDenomExactFour

/-! The pair theorem and its arithmetic refinement have the same
prime, granularity, and real-frequency convention. -/
namespace Cyclic.Orders.NearFour.Exact
set_option autoImplicit false

theorem measured_packet : Measured :=
  measured (pairs 8 (by decide)) refine_pairs

#print axioms measured_packet
end Cyclic.Orders.NearFour.Exact
