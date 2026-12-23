import OrdersExactFourJoin
import OrdersGowersExactFourMeasured
import OrdersDropExactFour
import OrdersPartnersExactFourIntegrate
import OrdersCoefficientsExactFour
import OrdersUnitsExactFourScale

/-! The measured packet is unconditional. After local symmetry
the quadratic and cubic witnesses are combined on the same block. -/
namespace Cyclic.Orders.NearFour.Exact
set_option autoImplicit false

theorem square_of_skew (h : SkewStep) : Dyadic 8 16 :=
  dyadic_four measured_packet (quadratic_of relative_graph h integrate)

theorem combined_of_skew (h : SkewStep) : Goal.Combined 4 :=
  combined_of_dyadic (square_of_skew h)

#print axioms measured_packet
#print axioms graphCoordinates
#print axioms square_of_skew
#print axioms combined_of_skew
end Cyclic.Orders.NearFour.Exact
