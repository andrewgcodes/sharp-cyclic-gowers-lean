import OrdersBlocksBridge
import OrdersBracket

/-! Exact block counts through the direct prime argument. -/
namespace Cyclic.Orders.Nil
set_option autoImplicit false

theorem blocks_prime {s : ℕ} (hs : 2 ≤ s) (hh : HaarBoundExact (s-1))
    (hq : Balance.Qualitative s) : Transfer.BlocksPrime s :=
  blocks_of_joint hs hh hq (fun h => h.presentation)

#print axioms blocks_prime
end Cyclic.Orders.Nil
