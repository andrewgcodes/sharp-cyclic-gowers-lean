import OrdersCoordExactFourProject
import OrdersUnitsExactFour

/-! The primitive integral cut follows from the same basis
reduction as the two real normed lattice steps. -/
namespace Cyclic.Orders.NearFour.Exact
set_option autoImplicit false

theorem project_of_seysen (hs : Seysen) : Project :=
  project_of_cut hs (projectionCut_of_seysen hs)

#print axioms project_of_seysen
end Cyclic.Orders.NearFour.Exact
