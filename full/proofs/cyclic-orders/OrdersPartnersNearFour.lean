import OrdersPartnersNearFourNoise
import OrdersPartnersNearFourAdapter
import OrdersLowerNearFourFinite
import OrdersLowerNearFourPull

noncomputable section
namespace Cyclic.Orders.NearFour
open Finset
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false


/-- A single popular restriction of an integer grid supports short
decompositions for every pair in a popular subevent. -/
theorem shared : Shared :=
  shared_of_finite (finite_shared Kernel.noise)

/-- The same choice when the event may depend on auxiliary randomness. -/
theorem shared_aux : SharedEvent := shared_event shared

#print axioms shared
#print axioms shared_aux
#print axioms split_formal

end Cyclic.Orders.NearFour
end
