import OrdersCommonTestTests
import OrdersStencilRows

/-! Hold the joint event fixed through all scalar
observations. The auxiliary row tags and the active progression
on the surface are shared. -/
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


structure Series (j e : ℕ) (B : AxisFamily n Y)
    (F : ZMod p → ZMod p → Vec v) (U : Vec d) where
  E : ZMod p × ZMod p → Prop
  own : ZMod p → ZMod p → Idx j
  pop : eps n ≤ pr E
  row : ∀ t, Surface j e B (project F t) U
  same : ∀ t, (row t).E = E
  tag : ∀ t a, ((row t).s a).own = own a

lemma absolute {T : ZMod p → Fin r → ℤ} {B : AxisFamily n (Meet.lift T)}
    (Q : Laws j l e d F (Meet.lift T)) (u t : Fin v) :
    SplitEvent (Q.entry u) B = SplitEvent (Q.entry t) B := rfl

#print axioms absolute
end Cyclic.Orders.Joint.Groups
end
