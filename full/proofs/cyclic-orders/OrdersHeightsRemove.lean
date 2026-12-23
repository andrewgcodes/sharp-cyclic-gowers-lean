import OrdersHeightsRows

/-! Return to the original table. Both scale factors
are global, so that one rescaling of all generators suffices. -/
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


open CommonTest (mul)

lemma remove {q D₀ a : ℕ} {V : Vec m} {S : ZMod p → Prop} {o : ZMod p}
    (hq : 1 ≤ q) (hD : 1 ≤ D₀) (h : Good k b a (mul q F) D₀ S o V) :
    Good k b a F 1 S o (Batch.divide (D₀*q) V) := by
  refine ⟨h.1,?_⟩
  intro x hx
  obtain ⟨u,hu⟩ := h.2 x hx
  refine ⟨u,?_⟩
  intro y z he i
  rw [one_smul]
  apply Batch.quotient (Nat.mul_pos hD hq)
  rw [mul_smul]
  simpa only [mul,Pi.smul_apply,smul_sub] using hu y z he i

#print axioms remove
end Cyclic.Orders.Joint.Groups
end
