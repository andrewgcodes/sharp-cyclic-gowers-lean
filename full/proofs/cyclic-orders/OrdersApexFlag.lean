import OrdersApexFlagRates
import OrdersCoordFlag
import OrdersLayersFlag
import OrdersLowerFlag

/-! From a symmetric packet on translated edges to an ordinary
polynomial derivative and one common Fourier box, at every fixed order. -/
namespace Cyclic.Orders.Flag
set_option autoImplicit false

theorem ordinary (r : ℕ) (hr : 2 ≤ r) : ProjectGraph r :=
  ordinary_of r hr (augment r) (hall r hr) (project r hr) make_projected (primitive r)

#print axioms ordinary
end Cyclic.Orders.Flag
