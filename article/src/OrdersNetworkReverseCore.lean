import OrdersNetworkReverseChain
import OrdersDescentReverse

/-! The only positive-weight face tests needed are at weights 1
through j. When k=2 no exact lower-order input is required. -/

noncomputable section
namespace Cyclic.Orders.Agreement
open Finset Coefficients Denom.Exact
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {H : Type} [AddCommGroup H] {k j a b n L M d t : ℕ}


theorem reverse_of (k j a b : ℕ) (hj : j+2 ≤ k)
    (hr : ∀ i ≤ j, ReverseRun k i a b)
    (he : ∀ e < j, Exact e a b)
    (hi : ∀ t, 2 ≤ t → t ≤ k → IntegralHeight t) :
    Reverse k j a b :=
  Recovery.recurse hj hr
    (fun i h hp => reverse_event k i a b hp (by omega) (he (i-1) (by omega))) hi

theorem reverse_two (a b : ℕ) (hi : IntegralHeight 2) : Reverse 2 0 a b := by
  apply reverse_of 2 0 a b (by decide)
  · intro i hi
    exact reverse_stage_of _ _ _ _ (by omega) (fun h hx hy => by omega)
  · intro e he
    omega
  · intro t ht ht'
    rwa [show t = 2 by omega]

#print axioms reverse_of
#print axioms reverse_two

end Cyclic.Orders.Agreement
end
