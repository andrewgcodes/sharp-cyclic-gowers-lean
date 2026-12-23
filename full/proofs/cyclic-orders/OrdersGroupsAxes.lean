import OrdersGroupsCollect

/-! The measurement budget fixes the label count
before the word length. In particular, the same axis family works
at every component, including those not used to choose the split. -/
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

lemma large (K J : ℕ) : 1 ≤ labels K J ∧ J ≤ labels K J ∧ 1+2*K ≤ labels K J := by
  unfold labels
  omega

set_option maxHeartbeats 3900000 in
theorem axes {K J C A R L : ℕ} {W : Vec h} (hn : 2 ≤ n)
    (hv : 1 ≤ v) (hA : 4*L ≤ A) (hL : labels K J ≤ L)
    (corners : Meet.CornersAt (labels K J) L)
    (D : CommonTest.Pair K J R C A n e W F) :
    ∃ (X : AxisFamily (L*n) (Meet.lift D.readout.z))
      (U : Vec (out C n h v + out C n h v + out C n h v + out C n h v)),
      Meet.Bounded _ X ∧ Nonempty (Series (labels K J*n) (Batch.budget n (K*n))
        X (mul D.readout.q F) U) := by
  obtain ⟨Q⟩ := CommonTest.tests D hn
  let i : Fin v := ⟨0,hv⟩
  obtain ⟨X,hX,hp⟩ := corners hn le_rfl
    (D.readout.tuple.mono (Nat.mul_le_mul_right n (large K J).2.1)) (Q.entry i)
  have ht : 1 ≤ L*n := Nat.mul_pos ((large K J).1.trans hL) (by omega)
  have hb : 4*(L*n) ≤ A*n := by rw [← mul_assoc];exact Nat.mul_le_mul_right _ hA
  obtain ⟨U,hU⟩ := collect Q ht hb i hp
  exact ⟨X,U,hX,hU⟩

#print axioms axes
end Cyclic.Orders.Joint.Groups
end
