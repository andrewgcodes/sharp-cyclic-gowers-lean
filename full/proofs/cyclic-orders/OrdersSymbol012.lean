import OrdersActivationMark

noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open Cube (pr)
open Sharp (eps)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false

open NearFour (Vec Lifts Freiman Separate)
open Menu (eval cost Offer shifted)
open Cyclic.Orders.Joint.Dilation (Seed Covers)
open Denom.Exact (IBox)

open Cyclic.Orders.Joint.Drift (Space step real)
open Cyclic.Orders.Joint.Activation (fill take live)
open NearFour.Metric (Close)
namespace Return.Anchored
variable {p : ℕ} [Fact (Nat.Prime p)] {H m n l w g x j k A J K t b : ℕ}
    {D : Point (ZMod p) → Prop} {F : Point (ZMod p) → ℝ}
    {Z : Return H m n l w g x j D F} (Y : Z.Anchored k A J K t b)
    {I : Type} [Fintype I] {d : ℕ}
open Cyclic.Orders.Joint.Probe (allCorners incidences)
open Cyclic.Orders.Joint.Response.Board.Chosen.Clocks (Active missing)
open Cyclic.Orders.Joint.Pilot (Star)

set_option maxHeartbeats 1800000 in
theorem symbol012 (a b : ZMod p) (v : Written p)
    (hw : Letter Z.board.b Z.board.refs.third.X v.1 v.2)
    (hs : ∀ i, Y.Domain (a,b,v.1 i))
    (h₁ : Y.Often 2 b v) (h₂ : Y.Often 0 a v) :
    ∃ z : Y.Symbol, z.out = eval (fun i => F (a,b,v.1 i)) v.2 ∧
      z.y 0 = a ∧ z.y 1 = b ∧ z.a 2 = none ∧
      z.evalValue 0 = Slots v.1 v.2 (Z.board.refs.row.plane.hidden b) ∧
      z.evalValue 1 = Slots v.1 v.2 (Z.board.refs.col.plane.hidden a) := by
  let e₁ : Y.LetterAt 0 := Y.mark 2 b a v hw hw.2.1 hs h₁
  let e₂ : Y.LetterAt 1 := Y.mark 0 a b v hw hw.2.1 hs h₂
  let terms : ∀ j, Option (Y.LetterAt j) := entries (A:=fun j => Option (Y.LetterAt j)) (some e₁) (some e₂) none
  let y : Fin 3 → ZMod p := ![a,b,0]
  let u := Z.board.sum012 a b v.1 v.2
  have hp : ∀ j, Y.atPoint j (terms j) (y j) := by
    intro j
    fin_cases j
    · exact Y.marked 2 b a v hw hw.2.1 hs h₁
    · exact Y.marked 0 a b v hw hw.2.1 hs h₂
    · intro e he;cases he
  have hl (j) := Y.sub _ (hs j).1.1.1
  have hlim : Z.board.bits+2 ≤ Z.rate := by have := Z.limit;omega
  have hq : IBox H Z.chosen.U (u-(Y.slot 0 (terms 0) (y 0)+
      Y.slot 1 (terms 1) (y 1)+Y.slot 2 (terms 2) (y 2))) := by
    have hz : Y.slot 2 (terms 2) (y 2) = 0 := Z.chosen.zero _ _
    rw [hz,add_zero,← sub_sub]
    exact Z.chosen.split012 hlim a b v.1 v.2 hw hl
  refine ⟨⟨u,terms,y,hp,hq⟩,?_,rfl,rfl,rfl,rfl,rfl⟩
  exact congrArg (fun f : Point (ZMod p) → ℝ => eval (fun i => f (a,b,v.1 i)) v.2) Z.input

#print axioms symbol012
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
