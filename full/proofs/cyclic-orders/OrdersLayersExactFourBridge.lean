import OrdersLayersExactFourIntegral
import OrdersLayersExactFourAssembly
import OrdersDescentExactFour

/-! With the active projection and stable charts realized, the only
remaining input is the simultaneous skew estimate. -/
namespace Cyclic.Orders.NearFour.Exact.Cubic
set_option autoImplicit false

theorem primitive_of_hall (h : Hall) : Primitive :=
  primitive_of_charts h (fun hn hu hq P hz hs hc => charts hn hu hq P hz hs hc)

#check @primitive_of_hall
#print axioms primitive_of_hall
end Cyclic.Orders.NearFour.Exact.Cubic
