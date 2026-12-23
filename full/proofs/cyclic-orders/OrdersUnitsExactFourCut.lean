import OrdersUnitsExactFour
import OrdersShortExactFour

/-! Remove the lattice reduction input using the normed-space bound. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
set_option autoImplicit false

theorem projectionCut : ProjectionCut := projectionCut_of_seysen seysen

#print axioms projectionCut
end Cyclic.Orders.NearFour.Exact
end
