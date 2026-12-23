import OrdersCommonTestJoined

/-! The dimension and the overhead for the common
measurement are chosen before the word budget. Both intersection
ranks account for the old scalar list only once. -/
noncomputable section
namespace Cyclic.Orders.Joint.CommonTest
open Finset
open NearFour (Vec Formal)
open Cube (pr)
open Ordered (Idx)
open Sharp (eps)
open Denom.Exact (IBox)
open Menu (eval)
open Digits (Measured)
open Cyclic.Orders.Joint.Batch (Family Rows Bundle unpack family project)
open Walks (Palette)
open Stencil (boxes)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p n v l d k e b m s K J A B C : ℕ} [NeZero p] {W : Vec d}
    {I : Type} [AddCommGroup I] [Fintype I]



def out (C n d v : ℕ) := C*(1+d+v*n^2)

structure Pair (K J B C A n e : ℕ) (W : Vec d) (g : I → ZMod p → Vec v) where
  base : Family n W e g
  rows : Rows (K*n) W g
  data : Bundle (Batch.pad base (Nat.le_add_right n (2*(K*n)))) rows
    ((A+J+1)*n) (Batch.rowWidth B K n d v)
  tests : Coherent.Triple data ((A+J)*n) (out C n d v)
  readout : Witness data (J*n)

theorem pair :
    ∃ K J : ℕ, 1 ≤ K ∧ 1 ≤ J ∧ ∀ A L : ℕ, 1 ≤ L →
    ∃ B C N : ℕ, 1 ≤ B ∧ 1 ≤ C ∧ ∀ {n v d e p : ℕ} [NeZero p],
      N ≤ n → 2 ≤ n → 1 ≤ v → v ≤ L*n → d ≤ L*n^3 → e ≤ n → p ≤ 2^(n^2+1) →
    ∀ {I : Type} [Fintype I] [AddCommGroup I] {W : Vec d} {g : I → ZMod p → Vec v},
      Family n W e g → Nonempty (Pair K J B C A n e W g) := by
  obtain ⟨K,hK,h⟩ := Batch.first
  obtain ⟨J,hJ,hj⟩ := witness
  let E := J*(1+2*K)
  refine ⟨K,E,hK,Nat.mul_pos hJ (by omega),?_⟩
  intro A L hL
  obtain ⟨B,N,hB,hb⟩ := h L (A+E+1) hL
  obtain ⟨C,N₂,hC,hc⟩ := Coherent.second (A:=L) (B:=B) (K:=K) (L:=A+E)
  obtain ⟨N₃,h₃⟩ := Filter.eventually_atTop.1 (NearFour.Extract.eventually_small (L^2) 4)
  refine ⟨B,C,max N (max N₂ N₃),hB,hC,?_⟩
  intro n v d e p _ hN hn hv hv' hd he hp I _ _ W g F
  obtain ⟨R,⟨D⟩⟩ := hb (by omega : N ≤ n) hn hv' hd he hp F
  obtain ⟨T⟩ := hc (by omega : N₂ ≤ n) hn hv hv' hd he D
  let u := Batch.budget n (K*n)
  have hu : n ≤ u := Nat.le_add_right _ _
  have h₁ : v*d ≤ 2^(48*u) := by
    apply (Nat.mul_le_mul hv' hd).trans
    rw [show L*n*(L*n^3) = L^2*n^4 by ring]
    exact (h₃ n (by omega)).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have h₂ := hj (hn.trans hu) (he.trans hu)
    (hp.trans (Nat.pow_le_pow_right (by decide)
      (Nat.add_le_add_right (Nat.pow_le_pow_left hu 2) _))) h₁ D
  have ht : E*n = J*u := by unfold E u Batch.budget;ring
  have hr : Nonempty (Witness D (E*n)) := by rw [ht];exact h₂
  exact ⟨⟨F,R,D,T,hr.some⟩⟩

#print axioms pair
end Cyclic.Orders.Joint.CommonTest
end
