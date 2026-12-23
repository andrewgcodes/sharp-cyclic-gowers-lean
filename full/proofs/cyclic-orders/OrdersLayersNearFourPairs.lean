import OrdersLayersNearFour
import OrdersRectNearFourDescriptors

/-! With the actual geometric descriptors, Pairs is the sole
remaining hypothesis of the analytic selection theorem. -/
namespace Cyclic.Orders.NearFour
set_option autoImplicit false

theorem glued_of_pairs (b : ℕ) (hb : 1 ≤ b) (hp : Pairs b) : Glued b (D b) := by
  obtain ⟨one,two⟩ := descriptors b hb hp
  exact glue_of_descriptors b hb (D b) (D.monotone b) one two

#print axioms glued_of_pairs
end Cyclic.Orders.NearFour
