import OrdersReturnTwoRestore

/-! A uniform choice of constants for the horizontal
and vertical labels and the side length. At this point only the
axis scale and the two earlier ranks enter the bound. -/
noncomputable section
namespace Cyclic.Orders.Joint.ReturnTwo
open Finset
open Sharp (eps)
open Cube (pr)
open Ordered (Idx)
open Denom.Exact (IBox)
open Cyclic.Orders.NearFour
open Cyclic.Orders.NearFour.Anchor (realZ)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false
variable {n p j r m d b l e k : ℕ} [NeZero p]

open Stencil (GoodRows)
open Ordered (D Row)
open Denom.Exact (ev)
open Stack (Family uncurryRow)
variable {a s N : ℕ} {W : Vec d} {V : Vec m} {f : ZMod p → ZMod p → ℝ}
    {S : ZMod p → Prop} {o : ZMod p}


open Stencil (charge bits)
variable {K C u : ℕ}

def side (K : ℕ) := 10020*bits K + Walks.side*bits K
def rank (K C : ℕ) := 1+8*C+Walks.factor₀*(bits K)^2*K
def price (K C : ℕ) := side K + (4+side K)*rank K C + 1

lemma bits_mul (K n : ℕ) : bits (K*n) = bits K*n := by unfold bits;ring
lemma side_mul (K n : ℕ) :
    side K*n = 10020*bits (K*n) + Walks.side*bits (K*n) := by
  unfold side
  rw [bits_mul]
  ring

lemma payments (hn : 1 ≤ n) (he : e ≤ n) (hK : 1 ≤ K) (hj : j ≤ K*n) :
    charge (K*n)+1+n+n ≤ side K*n ∧
    n+n+(K*n+(j+j))+(K*n+(j+j)) ≤ side K*n ∧
    max (n+e+1) (max (n+1) (2*(K*n)+(Walks.side*bits (K*n)+1))+1) ≤ side K*n := by
  have h : n ≤ K*n := Nat.le_mul_of_pos_left _ hK
  have hb : 100*(K*n) ≤ bits (K*n) := by unfold bits;omega
  rw [side_mul]
  unfold charge
  omega

lemma fee (hd : d ≤ n^3) (hr : r ≤ K*n) (hu : u = C*n^3)
    (hm : m ≤ u+u+u+u + (Walks.factor₀*(bits (K*n))^2*r + (u+u+u+u))) :
    d+m ≤ rank K C*n^3 := by
  apply (Nat.add_le_add hd hm).trans
  rw [hu,bits_mul]
  have hh := Nat.mul_le_mul_left (Walks.factor₀*(bits K*n)^2) hr
  have hx : rank K C*n^3 =
      n^3+(C*n^3+C*n^3+C*n^3+C*n^3 +
      (Walks.factor₀*(bits K*n)^2*(K*n)+(C*n^3+C*n^3+C*n^3+C*n^3))) := by
    unfold rank
    ring
  rw [hx]
  omega

#print axioms payments
#print axioms fee
end Cyclic.Orders.Joint.ReturnTwo
end
