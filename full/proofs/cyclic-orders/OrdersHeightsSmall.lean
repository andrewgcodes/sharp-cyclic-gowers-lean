import OrdersHeightsRates

/-! The temporary length of the scalar encoding has
a fixed polynomial bound. The scale threshold is independent of
the cyclic modulus. -/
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


def loadCost (A T C : ℕ) := A*T*(4*C*(1+A+A))

lemma small (hn : 2 ≤ n) (hT : 1 ≤ T) (hv : v ≤ A*n)
    (hd : d ≤ A*n^3) (hm : m ≤ T*n) (hu : u = out C n d v)
    (hs : loadCost A T C*n^5 ≤ 2^n) :
    Count v m*(u+u+u+u) ≤ 2^(48*bits (T*n)) := by
  have h₁ : v*n^2 ≤ A*n^3 := (Nat.mul_le_mul_right _ hv).trans_eq (by ring)
  have h₂ : 1+d+v*n^2 ≤ (1+A+A)*n^3 := by
    rw [add_mul,add_mul,one_mul]
    exact Nat.add_le_add (Nat.add_le_add (Nat.one_le_pow _ _ (by omega)) hd) h₁
  have h₃ : u ≤ C*((1+A+A)*n^3) := hu.le.trans (Nat.mul_le_mul_left C h₂)
  have h₄ : n ≤ T*n := Nat.le_mul_of_pos_left _ hT
  apply le_trans _ (hs.trans (Nat.pow_le_pow_right (by decide) (by unfold bits;omega)))
  simp only [Count,Fintype.card_prod,Fintype.card_fin]
  apply (Nat.mul_le_mul (Nat.mul_le_mul hv hm)
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h₃ h₃) h₃) h₃)).trans
  unfold loadCost
  exact le_of_eq (by ring)

#print axioms small
end Cyclic.Orders.Joint.Groups
end
