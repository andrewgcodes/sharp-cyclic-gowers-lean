import OrdersNearFourWords
import OrdersCoefficientsNearFour
import OrdersPartnersNearFour
import OrdersReturnNearFourAssembly

/-! One regular visible tuple in each variable. The number of
hidden quadratic coordinates costs one extra factor t at bit
budget t^b, for every fixed positive b. -/
namespace Cyclic.Orders.NearFour
set_option autoImplicit false

theorem pairs (b : ℕ) (hb : 1 ≤ b) : Pairs b :=
  pairs_of b hb shared (Slope.words Slope.metric_lift)

#print axioms pairs
end Cyclic.Orders.NearFour
