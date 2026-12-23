import OrdersGroupsSide

/-! Freeze a single set of shifts and the total before
choosing any component. The common generator list is the same
concatenation of four lists at the frozen totals. -/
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


theorem collect (Q : Laws j l e d F Y) (hn : 1 ≤ n) (hl : 4*n ≤ l)
    (t : Fin v) (hs : eps n ≤ pr (SplitEvent (Q.entry t) B)) :
    ∃ U : Vec (d+d+d+d), Nonempty (Series j e B F U) := by
  obtain ⟨a,w,hp⟩ := freeze_box hs
  obtain ⟨U,h₀,h₁,h₂,h₃⟩ := pay_four e (Q.U a) (Q.U (a+w.1.1))
    (Q.U (a+w.2.1.1)) (Q.U (a+w.2.2.1))
  choose R hR hS using fun i => side (B:=B) (Q.entry i) hn hl a w U h₀ h₁ h₂ h₃ hp
  exact ⟨U,⟨⟨_,Q.one,hp,R,hR,hS⟩⟩⟩

#print axioms collect
end Cyclic.Orders.Joint.Groups
end
