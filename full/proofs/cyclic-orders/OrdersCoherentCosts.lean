import OrdersCoherentTriple

/-! The number of new scalar entries grows linearly
in the number of coordinates. The original rank enters once,
including after the second intersection. -/
noncomputable section
namespace Cyclic.Orders.Joint.Coherent
open Finset
open Cube (pr pr_mono)
open Sharp (eps)
open Denom.Exact (IBox)
open NearFour (Vec Formal)
open NearFour.Three (box_neg box_add box_sub)
open Walks (Palette)
open Stencil (boxes)
open Menu (eval cost)
open Ordered (Idx)
open scoped Classical BigOperators
set_option autoImplicit false
variable {n v p A d e r k l j b s m : ℕ} [NeZero p]
  {I H : Type} [AddCommGroup I] [Fintype I] [AddCommGroup H] [Fintype H]
  {W : Vec d} {U : Vec r} {f : I → H → Vec v}
open Cyclic.Orders.Joint.Batch (Rows Family Bundle project family unpack)
open Cyclic.Orders.Joint.Replicas (pay matchAt three)
open Drop (Trio total move)
variable {K : ℕ} {F : Family n W e f} {R : Rows s W f} (D : Bundle F R m K)


def totalPrice (A B K L : ℕ) := 10+A+B+K+L+K*A*4+B*(1+A+K*A)

lemma costs {B K L : ℕ}
    (hn : 2 ≤ n) (hv : v ≤ A*n) (hd : d ≤ A*n^3) (he : e ≤ n)
    (hr : r ≤ Batch.rowWidth B K n d v) :
    let N := Batch.budget n (K*n)
    K*n ≤ Wide.tags N ∧ L*n+1+K*n+3 ≤ totalPrice A B K L*N ∧
    K*n+(L*n+1+(N+e)+4)+1 ≤ totalPrice A B K L*N ∧
    K*n*v+K*n*v+K*n*v ≤ totalPrice A B K L*N^3 ∧
    d+r ≤ totalPrice A B K L*N^4 := by
  intro N
  have hx : n ≤ N := by unfold N Batch.budget;omega
  have h₀ : n^3 ≤ N^4 := (Nat.pow_le_pow_left hx 3).trans (Nat.pow_le_pow_right (by omega) (by decide))
  have h₁ : n^2 ≤ N^3 := (Nat.pow_le_pow_left hx 2).trans (Nat.pow_le_pow_right (by omega) (by decide))
  have hy : K*n*v ≤ K*A*n^2 := (Nat.mul_le_mul_left (K*n) hv).trans_eq (by ring)
  have hz : K*n*v*n ≤ K*A*n^3 := (Nat.mul_le_mul_right n hy).trans_eq (by ring)
  have ha' : 10+K+L ≤ totalPrice A B K L := by unfold totalPrice;omega
  have hs := Nat.mul_le_mul_right N ha'
  have hk : K*n ≤ N := by unfold N Batch.budget;omega
  have hL := Nat.mul_le_mul_left L hx
  simp only [add_mul] at hs
  refine ⟨by unfold Wide.tags;omega,by omega,by omega,?_,?_⟩
  · apply le_trans (b:=K*A*3*n^2) (by rw [show K*A*3*n^2=3*(K*A*n^2) by ring];omega)
    exact Nat.mul_le_mul (by unfold totalPrice;omega) h₁
  have hq : 1+d+K*n*v*n ≤ (1+A+K*A)*n^3 := by
    rw [add_mul,add_mul,one_mul]
    exact Nat.add_le_add (Nat.add_le_add (Nat.one_le_pow _ _ (by omega)) hd) hz
  apply (Nat.add_le_add hd (hr.trans (Nat.mul_le_mul_left B hq))).trans
  rw [← mul_assoc B,← add_mul]
  exact Nat.mul_le_mul (by unfold totalPrice;omega) h₀

#print axioms costs
end Cyclic.Orders.Joint.Coherent
end
