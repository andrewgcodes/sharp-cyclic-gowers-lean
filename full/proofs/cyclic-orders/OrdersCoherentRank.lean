import OrdersCoherentCosts

/-! The input list is shared and the private lists
are concatenated across the three positions. -/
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


def amount (B K : ℕ) := 1+B*(1+K)+3*K*(1+2*K)

lemma rank_bound {B K : ℕ} (hr : r ≤ Batch.rowWidth B K n d v) :
    1+(d+r)+(K*n*v+K*n*v+K*n*v)*Batch.budget n (K*n) ≤
      amount B K*(1+d+v*n^2) := by
  let M := 1+d+v*n^2
  have hs : 1+d+K*n*v*n ≤ (1+K)*M := by
    rw [add_mul,one_mul]
    have h₁ : 1+d ≤ M := by unfold M;omega
    have h₂ : K*n*v*n ≤ K*M :=
      (show K*n*v*n=K*(v*n^2) by ring).le.trans (Nat.mul_le_mul_left _
        (show v*n^2 ≤ M by unfold M;omega))
    exact Nat.add_le_add h₁ h₂
  have ht : r ≤ B*(1+K)*M := by
    rw [mul_assoc B]
    exact hr.trans (Nat.mul_le_mul_left B hs)
  have hw : (K*n*v+K*n*v+K*n*v)*Batch.budget n (K*n) ≤ 3*K*(1+2*K)*M := by
    apply le_trans _ (Nat.mul_le_mul_left (3*K*(1+2*K)) (show v*n^2 ≤ M by unfold M;omega))
    unfold Batch.budget
    exact le_of_eq (by ring)
  change _ ≤ amount B K*M
  unfold amount
  conv_rhs => rw [add_mul,add_mul,one_mul]
  have h₁ : 1+d ≤ M := by unfold M;omega
  omega

#print axioms rank_bound
end Cyclic.Orders.Joint.Coherent
end
