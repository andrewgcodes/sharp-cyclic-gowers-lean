import OrdersDenomExactFourBridge
import OrdersPromoteExactFour

/-! All arithmetic inputs to the two tests are now unconditional. -/
namespace Cyclic.Orders.NearFour.Exact
set_option autoImplicit false

theorem resolve : Resolve := resolve_of_pre (pre_resolve_of_halving halving)

theorem refine_pairs : Refine := refine_of_resolve resolve

#print axioms normalize
#print axioms resolve
#print axioms refine_pairs
end Cyclic.Orders.NearFour.Exact
