import OrdersNetworkReverseCore
import OrdersControlReverse

/-! Final reverse induction for a layered real labelling. The losses
in the density exponent depend on the fixed orders alone. -/

noncomputable section
namespace Cyclic.Orders.Agreement
open Finset Coefficients Denom.Exact
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {H : Type} [AddCommGroup H] {k j a b n L M d t : ℕ}


theorem reverse_step (k j a b : ℕ) (hj : 1 ≤ j) (hjk : j+2 ≤ k)
    (he : ∀ e, e+3 ≤ k → Exact e a b)
    (hi : IntegralHeight (k-j)) : Recovery.Step k j a b :=
  Recovery.step hj (Recovery.capture hjk
    (reverse_stage_range k j a b hjk (fun e _ h => he e h))
    (fun hp => reverse_event k j a b hp (by omega) (he (j-1) (by omega))) hi)

theorem reverse_range (k j a b : ℕ) (hj : j+2 ≤ k)
    (he : ∀ e, e+3 ≤ k → Exact e a b)
    (hi : ∀ t, 2 ≤ t → t ≤ k → IntegralHeight t) : Reverse k j a b :=
  reverse_of k j a b hj
    (fun i h => reverse_stage_range k i a b (by omega) (fun e _ ht => he e ht))
    (fun e h => he e (by omega)) hi

theorem reverse (k j a b : ℕ) (_hk : 2 ≤ k) (hj : j+2 ≤ k) (_ha : 1 ≤ a) (_hb : 1 ≤ b)
    (he : ∀ e, e+2 ≤ k → Exact e a b)
    (hi : ∀ t, 2 ≤ t → t ≤ k → IntegralHeight t) : Reverse k j a b :=
  reverse_range k j a b hj (fun e h => he e (by omega)) hi

#print axioms reverse_step
#print axioms reverse_range
#print axioms reverse

end Cyclic.Orders.Agreement
end
