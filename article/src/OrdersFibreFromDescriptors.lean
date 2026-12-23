import OrdersFibreBase
import OrdersDescentQuantRealize
import OrdersPartnersQuant

/-! Polynomial tests from the prescribed-frequency descriptor alone. -/
noncomputable section
namespace Cyclic.Orders.Fibre
set_option autoImplicit false

theorem from_descriptors (r : ℕ) (hr : 1 ≤ r) (h : Descriptors r) :
    Prime (r+2) (@Test (r+1)) :=
  inverse r hr h (cells r hr) (pack r hr).realizes (products r hr)

#check from_descriptors
#print axioms from_descriptors
end Cyclic.Orders.Fibre
end
