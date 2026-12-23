import OrdersHeightsRemove

/-! The only cost of the tuple encoding beyond
the scalar comparison is the linear number of columns for each
output coordinate and each horizontal axis. -/
noncomputable section
namespace Cyclic.Orders.Joint.Groups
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

open CommonTest (Laws)
open Batch (project)
open Cyclic.Orders.NearFour.PairProof
open Rect (fixBox Samples)
open Cube (pr_mono)
variable {v h : ℕ} {F : ZMod p → ZMod p → Vec v} {Y : ZMod p → Vec r}
  {B : AxisFamily n Y} {U : Vec d}
open Stencil (height bits)
variable (G : Series j e B F U)


open CommonTest (out labels)
variable {K J L A C T R u : ℕ}


def units (C T L : ℕ) := 1+8*C+L*bits T*T

def bill (T L : ℕ) := 12+30*T+L*bits T

lemma price (hn : 2 ≤ n) (hT : 1 ≤ T) (hj : j ≤ T*n) (he : e ≤ T*n) :
    fee (T*n) (L*bits (T*n))+1+n+n ≤ bill T L*n ∧
    n+n+(T*n+(j+j))+(T*n+(j+j)) ≤ bill T L*n ∧
    max (n+e+1) (max (e+1) (2*(T*n)+(L*bits (T*n)+1))+1) ≤ bill T L*n := by
  have ht : n ≤ T*n := Nat.le_mul_of_pos_left _ hT
  unfold fee bill
  rw [show bits (T*n) = bits T*n by unfold bits;ring]
  simp only [add_mul,mul_assoc]
  omega

lemma column_count (hm : m ≤ T*n) (hu : u = out C n d v) :
    d + (u+u+u+u + (L*bits (T*n)*Count v m + (u+u+u+u))) ≤ units C T L*(1+d+v*n^2) := by
  let x := 1+d+v*n^2
  have hd : d ≤ x := by unfold x;omega
  have h' : L*bits (T*n)*Count v m ≤ L*bits T*T*x := by
    rw [show bits (T*n) = bits T*n by unfold bits;ring]
    simp only [Count,Fintype.card_prod,Fintype.card_fin]
    apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left v hm)).trans
    rw [show L*(bits T*n)*(v*(T*n)) = L*bits T*T*(v*n^2) by ring]
    exact Nat.mul_le_mul_left _ (show v*n^2 ≤ x by unfold x;omega)
  change _ ≤ units C T L*x
  change u = C*x at hu
  unfold units
  conv_rhs => rw [add_mul,add_mul,one_mul,mul_assoc 8]
  omega

#print axioms price
#print axioms column_count
end Cyclic.Orders.Joint.Groups
end
