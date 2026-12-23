import OrdersCoordExactFourReduced
import OrdersShortExactFour

/-! The projected state and block bounds, uniform in the prime. -/
namespace Cyclic.Orders.NearFour.Exact
set_option autoImplicit false

theorem project : Project := project_of_seysen seysen

#print axioms project
end Cyclic.Orders.NearFour.Exact
