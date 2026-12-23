import OrdersLayersFinish
import OrdersPromote

/-! Sharp Haar compression at every positive step, conditional only
on the sharp finite-group sparse rank theorem through that step. -/
noncomputable section
namespace Cyclic.Orders.Nil
set_option autoImplicit false

theorem haar_bound_exact (k : ℕ) (hk : 1 ≤ k)
    (h : ∀ j, 1 ≤ j → j ≤ k → Goal.ExactSparse j) : HaarBoundExact k :=
  haar_bound_of_promotion k hk h (fun l _ _ => sharpPromote l)

#print HaarBoundExact
#print axioms haar_bound_exact
end Cyclic.Orders.Nil
end
