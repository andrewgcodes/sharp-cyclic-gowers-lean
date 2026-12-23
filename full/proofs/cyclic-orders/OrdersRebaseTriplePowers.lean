import OrdersRebaseTripleTime

/-! Select a representative of each clock. The ordered
product of their powers represents the exact joint time
even at simultaneous wraps of the three clocks. -/
noncomputable section
namespace Cyclic.Orders.Joint.Rebase
open Finset
open NearFour (Vec AffineLift)
open Nil (integral)
open scoped Classical BigOperators
set_option autoImplicit false
open Shear (CubicForm QuadraticForm combined jointPoint total)
variable {N p n C d r s : ℕ} {B : ℝ}
variable {U : JointTime N p → Vec r} {V : JointTime N p → Vec s}
variable {w : JointTime N p → ℂ} {F : CubicForm r} {H : QuadraticForm s}


def word (G : Nil.Model d) (a b c : Vec d) (i j k : ℕ) :=
  G.mul (G.mul (G.pow a i) (G.pow b j)) (G.pow c k)

def visit [NeZero N] [NeZero p] (G : Nil.Model d) (a b c : Vec d)
    (x : ZMod N) (z : Low p) :=
  G.mul (G.mul (G.orbit a x) (G.orbit b (z 0))) (G.orbit c (z 1))

variable {a b c : Vec (total r s)}
variable (h : FaithfulPair B U V w) (ha : Represents F H U V (mainAxis N p) a)
    (hb : Represents F H U V (lowFirst N p) b) (hc : Represents F H U V (lowSecond N p) c)

include h ha hb hc

theorem word_represents (i j k : ℕ) :
    Represents F H U V (atTime N p i j k) (word (combined r s) a b c i j k) := by
  rw [← time_sum]
  exact ((ha.pow h i).mul (hb.pow h j) h).mul (hc.pow h k) h

theorem word_period (i j k : ℕ) :
    integral (word (combined r s) a b c i j k) ↔ N ∣ i ∧ p ∣ j ∧ p ∣ k :=
  ((word_represents h ha hb hc i j k).return_iff h).trans (atTime_zero N p i j k)

theorem visit_represents [NeZero N] [NeZero p] (x : ZMod N) (z : Low p) :
    Represents F H U V (x,z) (visit (combined r s) a b c x z) := by
  have he := word_represents h ha hb hc x.val (z 0).val (z 1).val
  rw [atTime_val] at he
  exact he

#print axioms word_represents
#print axioms word_period
#print axioms visit_represents

end Cyclic.Orders.Joint.Rebase
end
