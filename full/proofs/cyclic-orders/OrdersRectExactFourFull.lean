import OrdersRectExactFour
import OrdersPromoteExactFour

/-! Both comparison axes with the covering and halving theorems
specialized at their actual budgets. -/
namespace Cyclic.Orders.NearFour.Exact
set_option autoImplicit false

theorem axis_step_full : Axis.Step := axis_step row_cover halving slope_expansion

theorem pre_resolve_full : PreResolve := pre_resolve_of_step axis_step_full

#print axioms axis_step_full
#print axioms pre_resolve_full
end Cyclic.Orders.NearFour.Exact
