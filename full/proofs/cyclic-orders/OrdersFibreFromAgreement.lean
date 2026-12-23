import OrdersFibreFromDescriptors
import OrdersNetworkQuant

/-! Assemble the quantitative prime theorem from the single sparse
agreement input at the top order. -/
noncomputable section
namespace Cyclic.Orders.Fibre
set_option autoImplicit false

theorem from_agreement (r : ℕ) (hr : 1 ≤ r) (h : Agreement r) :
    Prime (r+2) (@Test (r+1)) :=
  from_descriptors r hr (descriptors r hr h)

theorem all_orders (r : ℕ) (h : 1 ≤ r → Agreement r) : Prime (r+2) (@Test (r+1)) := by
  cases r with
  | zero => exact prime_two 1 le_rfl
  | succ r => exact from_agreement (r+1) (Nat.succ_pos r) (h (Nat.succ_pos r))

#check from_agreement
#check all_orders
#print axioms from_agreement
#print axioms all_orders
end Cyclic.Orders.Fibre
end
