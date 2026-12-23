import OrdersRectExactFourStep
import OrdersOrderedExactFourResolve
import OrdersReturnExactFour
import OrdersOrderedExactFour

/-! Both arithmetic tests. Label retention always uses the t^8
budget, while the probes may lose t^17 bits of cardinality.
The output test is simultaneous over both retained projections. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
set_option autoImplicit false

theorem pre_resolve (hc : RowCover) (hh : Halving) (hs : SlopeExpansion) : PreResolve :=
  pre_resolve_of_step (axis_step hc hh hs)

theorem pre_resolve_of_halving (hh : Halving) : PreResolve :=
  pre_resolve row_cover hh slope_expansion

#print axioms pre_resolve
#print axioms pre_resolve_of_halving
end Cyclic.Orders.NearFour.Exact
end
