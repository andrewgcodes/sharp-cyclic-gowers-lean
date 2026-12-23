import OrdersLayersExactFourBridge
import OrdersLowerExactFour

/-! From a measured packet to four guarded cubic readouts with a
common narrow kernel and exact scale accounting. -/
namespace Cyclic.Orders.NearFour.Exact.Cubic
set_option autoImplicit false

theorem primitive : Primitive := primitive_of_hall hall

#print Primitive
#print axioms primitive
#print axioms guarded_blocks
end Cyclic.Orders.NearFour.Exact.Cubic
