import OrdersCoherentRank

/-! The number of test labels and the density bound
are fixed before choosing the word precision. There is a single
partition at each role, for all coordinates. -/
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


theorem second {A B K L : ℕ} :
    ∃ C N : ℕ, 1 ≤ C ∧ ∀ {n v d e : ℕ}, N ≤ n → 2 ≤ n → 1 ≤ v → v ≤ A*n →
    d ≤ A*n^3 → e ≤ n →
    ∀ {I H : Type} [AddCommGroup I] [Fintype I] [AddCommGroup H] [Fintype H]
      {W : Vec d} {f : I → H → Vec v}
      {F : Family (Batch.budget n (K*n)) W e f}
      {R : Rows (K*n) W f}
      (D : Bundle F R ((L+1)*n) (Batch.rowWidth B K n d v)),
        Nonempty (Triple D (L*n) (C*(1+d+v*n^2))) := by
  obtain ⟨C,N,hC,h⟩ := Batch.bound (totalPrice A B K L) (by unfold totalPrice;omega)
  refine ⟨C*amount B K,N,Nat.mul_pos hC (by unfold amount;omega),?_⟩
  intro n v d e hN hn hv hv' hd he I H _ _ _ _ W f F R D
  obtain ⟨hs,h₁,h₂,h₃,h₄⟩ := costs (L:=L) hn hv' hd he D.rank
  have ht : n ≤ Batch.budget n (K*n) := Nat.le_add_right _ _
  apply build D ⟨0,hv⟩ hs (by omega) (by rw [add_mul,one_mul];omega) h₁ h₂
  intro X _ _ P V
  obtain ⟨j,U,hj,hU⟩ := h (hN.trans ht) (hn.trans ht) h₃ h₄ P V
  rw [mul_assoc C]
  exact ⟨j,U,hj.trans (Nat.mul_le_mul_left _ (rank_bound D.rank)),hU⟩

#print axioms second
end Cyclic.Orders.Joint.Coherent
end
