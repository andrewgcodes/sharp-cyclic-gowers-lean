import OrdersBracketForwardAssembly
import OrdersReturnVariable

/-! Forward step from a common top row and variable lower alphabet to
a smaller degree after subtraction on the prime-power cover. -/
noncomputable section
namespace Cyclic.Orders.Agreement
set_option autoImplicit false

theorem forwardII (k j a b : ℕ) (hj : 1 ≤ j) (hjk : j+1 < k)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (he : Exact (j-1) a b) : ForwardII k j a b :=
  forwardII_of_reduction k j a b hj hjk ha hb (reduce_mixed k j a b hj he)

#print ForwardII
#print axioms forwardII
end Cyclic.Orders.Agreement
end
