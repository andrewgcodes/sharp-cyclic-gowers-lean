import OrdersGroupsAxes

/-! The comparison, the axis selection and the four
frozen lists are available at fixed cost for the whole input. -/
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


open CommonTest (labels out mul)

theorem joint (L : ℕ) (hL : 1 ≤ L) :
    ∃ K J T R C N : ℕ, 1 ≤ K ∧ 1 ≤ J ∧ labels K J ≤ T ∧ 1 ≤ R ∧ 1 ≤ C ∧
      ∀ {p n v d e : ℕ} [NeZero p], N ≤ n → 2 ≤ n → 1 ≤ v → v ≤ L*n → d ≤ L*n^3 →
      e ≤ n → p ≤ 2^(n^2+1) → ∀ {W : Vec d} {F : ZMod p → ZMod p → Vec v},
      Batch.Family n W e F →
      let u := out C n d v
      ∃ (Q : CommonTest.Pair K J R C (4*T) n e W F)
        (X : AxisFamily (T*n) (Meet.lift Q.readout.z)) (U : Vec (u+u+u+u)),
        Meet.Bounded _ X ∧ Nonempty (Series (labels K J*n) (Batch.budget n (K*n))
          X (mul Q.readout.q F) U) := by
  obtain ⟨K,J,hK,hJ,h⟩ := CommonTest.pair
  obtain ⟨T,hT,h'⟩ := Meet.corners _ (large K J).1
  obtain ⟨R,C,N,hR,hC,hQ⟩ := h (4*T) L hL
  refine ⟨K,J,T,R,C,N,hK,hJ,hT,hR,hC,?_⟩
  intro p n v d e _ hN hn hv hv' hd he hp W F hF u
  obtain ⟨Q⟩ := hQ hN hn hv hv' hd he hp hF
  exact ⟨Q,axes hn hv le_rfl hT h' Q⟩

#print axioms joint
end Cyclic.Orders.Joint.Groups
end
