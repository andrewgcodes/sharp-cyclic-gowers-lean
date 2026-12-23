import OrdersReturnNearFourRates
import OrdersOrderedNearFourReal
import OrdersGowersNearFourPredict
import OrdersShortNearFourEvent
import OrdersNetworkNearFourAnchor
import OrdersDenomNearFour
import OrdersDropNearFour
import OrdersRectNearFour

/-! Pair reduction conditional only on the shared observation and
the interval-to-readout theorem, supplied by the two remaining links. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open PairProof
set_option autoImplicit false

theorem pairs_of (b : ℕ) (hb : 1 ≤ b) (hS : Shared) (hW : Slope.Words) : Pairs b := by
  have cap := capacityReal b hb
  have pilot := first hb tagged_lifts stable_grid cap
  have obs := corners (three_shared (shared_event hS)) (anchor_bridge anchors)
  exact conclude hb tagged_lifts (matching hb pilot (triples b hb cap) obs (readout hW))
    (recover tagged_lifts graph_lifts)

#print axioms pairs_of
end Cyclic.Orders.NearFour
end
