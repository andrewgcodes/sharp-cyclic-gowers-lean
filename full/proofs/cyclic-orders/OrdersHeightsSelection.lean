import OrdersHeightsSmall

/-! Choose the popular set and the shared generators
before specifying any output coordinate. The side and rank charges
include restoration from two retained rows. -/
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


def Selection (n e d M H : ℕ) (F : ZMod p → ZMod p → Vec v) :=
  ∃ (S : ZMod p → Prop) (o : ZMod p) (a k b m : ℕ) (V : Vec m),
    Good k b a F 1 S o V ∧ a+1+n+n ≤ M*n ∧ n+n+k+k ≤ M*n ∧
    max (n+e+1) (b+1) ≤ M*n ∧ d+m ≤ H*(1+d+v*n^2)

set_option maxHeartbeats 5000000 in
theorem selection (A : ℕ) (ha : 1 ≤ A) :
    ∃ M H N : ℕ, 1 ≤ M ∧ 1 ≤ H ∧ ∀ {p n v d e : ℕ} [NeZero p],
      N ≤ n → 2 ≤ n → 1 ≤ v → v ≤ A*n → d ≤ A*n^3 → e ≤ n → p ≤ 2^(n^2+1) →
      ∀ {W : Vec d} {F : ZMod p → ZMod p → Vec v}, Batch.Family n W e F →
        Selection n e d M H F := by
  obtain ⟨K,J,T,R,C,N,_,_,hT,_,_,h⟩ := joint A ha
  obtain ⟨L,_,hc⟩ := cut
  obtain ⟨N₁,h₁⟩ := Filter.eventually_atTop.1 (NearFour.Extract.eventually_small (loadCost A T C) 5)
  refine ⟨bill T L,units C T L,max N N₁,by unfold bill;omega,by unfold units;omega,?_⟩
  intro p n v d e _ hN hn hv hv' hd he hp W F hF
  let u := out C n d v
  obtain ⟨Q,X,U,hX,⟨G⟩⟩ := h (le_of_max_le_left hN) hn hv hv' hd he hp hF
  have ht := (large K J).1.trans hT
  have hk : n ≤ T*n := Nat.le_mul_of_pos_left _ ht
  have hm : p ≤ 2^((T*n)^2+1) :=
    hp.trans (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right (Nat.pow_le_pow_left hk 2) _))
  have hb : Batch.budget n (K*n) ≤ T*n := by
    have hh := Nat.mul_le_mul_right n ((large K J).2.2.trans hT)
    rw [add_mul,one_mul,mul_assoc] at hh
    exact hh
  have hs := small hn ht hv' hd X.size (u:=u) rfl (h₁ n (le_of_max_le_right hN))
  obtain ⟨S,o,V,hV⟩ := rows G (by omega) hX (hc G (by omega) hb hm hs)
  obtain ⟨h₁,h₂,h₃⟩ := price (L:=L) hn ht (Nat.mul_le_mul_right n hT) hb
  have hh := remove (F:=F) Q.readout.lo X.dpos hV
  refine ⟨S,o,_,_,_,_,_,hh,h₁,h₂,?_,column_count (u:=u) X.size rfl⟩
  have h₀ := he.trans hk
  have h₄ : e ≤ Batch.budget n (K*n) := he.trans (Nat.le_add_right _ _)
  omega

#print axioms selection
end Cyclic.Orders.Joint.Groups
end
