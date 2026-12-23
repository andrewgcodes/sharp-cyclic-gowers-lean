import OrdersRectFlagAssembly
import OrdersControlFlag

/-! Coherent masks with a common polynomial-side frequency box. -/
namespace Cyclic.Orders.Flag
set_option autoImplicit false

theorem masks (r : ℕ) (hr : 2 ≤ r) : MaskTheorem r :=
  masks_of_observation r (masked r hr)

#print axioms masks
end Cyclic.Orders.Flag
