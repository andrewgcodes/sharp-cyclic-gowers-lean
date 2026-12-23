import OrdersScaledNextTest

/-! The number of tags and the density exponent are
independent of the word length and of the coefficient widths.
The sampling parameters for the second test may use those
widths. -/
noncomputable section
namespace Cyclic.Orders.Joint.ScaledPair
open Finset Denom.Exact
open Ordered (Idx Row PrefixOK PrefixErr slice)
open NearFour (Vec Formal Lifts)
open NearFour.Metric (Close)
open Walks (Palette)
open Cube (pr pr_mono)
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {G Z : Type} [AddCommGroup G] [AddCommGroup Z] [Module ℝ Z]
    {n m p r d k l s b a c j : ℕ}
    {π : Vec r →+ G} {cover : Z →+ G}
    {F : ZMod p → ZMod p → G}
open Drop (Trio)
variable {C K A t : ℕ} {Q : Pair p → Prop}

section
def allowance (C K A L : ℕ) := 10*C + K + A + L + 24

lemma allowance_bound {L : ℕ} (hn : 1 ≤ n) (hm : m ≤ A*n)
    (hj : j ≤ C*n) (hk : k ≤ C*n) (ha : a ≤ C*n) (hl : l ≤ L*n) :
    (six_cost n m j k l a + (K*n+1))+5 ≤ allowance C K A L*n := by
  unfold six_cost bits allowance
  simp only [Nat.add_mul,mul_assoc 10]
  omega

lemma prime_bound (hn : 1 ≤ n) (hj : j ≤ C*n) :
    bits n j + bits n j + 1 ≤ (6*C+5)*n := by
  unfold bits
  rw [add_mul (6*C),mul_assoc]
  omega

#print axioms allowance_bound
end

end Cyclic.Orders.Joint.ScaledPair
end
