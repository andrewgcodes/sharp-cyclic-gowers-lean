import OrdersReplicasPair
import OrdersDenomNearFourRadix
import OrdersScaleMeasured
import OrdersOrderedQuad

/-! Repeat an arbitrary cyclic function on a prime
cycle. Two pairs with the same sum have equal unreduced sums
whenever one extra carry bit also agrees. -/
noncomputable section
namespace Cyclic.Orders.Joint.Digits
open Finset
open Sharp (eps)
open Cube (pr)
open Ordered (Idx)
open NearFour (Vec Lifts Regular defect)
open NearFour.Slope (Y read alt4)
open Denom.Exact (ev IBox)
open NearFour.Exact.Spectral (boxBalls)
open NearFour.Metric (Close)
open Drift (step real project Space)
open scoped Classical BigOperators
set_option autoImplicit false
variable {n k b m l d p r s e : ℕ} [NeZero m] [NeZero p]
   {W : Fin d → ℝ} {f : ZMod m → ℝ}



def carry (a b : ZMod p) : Bool := decide (a.val + b.val < p)

lemma addition (a b : ZMod p) :
    a.val + b.val = (a+b).val + (if carry a b then 0 else p) := by
  unfold carry
  by_cases h : a.val + b.val < p
  · simp [h,ZMod.val_add_of_lt h]
  simp only [decide_eq_true_eq,if_neg h]
  exact ZMod.val_add_val_of_le (le_of_not_gt h)

lemma matched {a b c d : ZMod p} (he : a+b=c+d) (hc : carry a b = carry c d) :
    a.val+b.val=c.val+d.val := by
  rw [addition a b,addition c d,he,hc]

def restrict (m : ℕ) (a : ZMod p) : ZMod m := a.val

omit [NeZero m] in
lemma restrict_sum {a b c d : ZMod p} (he : a+b=c+d) (hc : carry a b = carry c d) :
    restrict m a + restrict m b = restrict m c + restrict m d := by
  simp only [restrict,← Nat.cast_add,matched he hc]

#print axioms addition
#print axioms restrict_sum
end Cyclic.Orders.Joint.Digits
end
