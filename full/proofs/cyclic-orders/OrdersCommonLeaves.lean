import OrdersCommonCount

/-! For activated letters a zero response measurement belongs
to the fixed subgroup, even if the letters use different anchor
labels and the two possible orientations. -/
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

open NearFour.Slope (Gap)
open Cyclic.Orders.Joint.Probe (Net allRelations tolerance allCorners)
open Cyclic.Orders.Joint.Response.Board.Chosen.Clocks (probeCost total bits)

open Cyclic.Orders.Joint.Response.Board.Chosen.Clocks (Active)
namespace Return.Anchored

variable {p : ℕ} [Fact (Nat.Prime p)] {H m n l w g x j k A J K t b : ℕ}
  {D : Point (ZMod p) → Prop} {F : Point (ZMod p) → ℝ}
  {Z : Return H m n l w g x j D F} (Y : Z.Anchored k A J K t b)

abbrev LetterAt (i : Fin 3) := Active Y.pair i (Board.label i Y.c) (Board.label i Y.a)

theorem relation {I : Type} [Fintype I] (i : Fin 3)
    (e : I → Y.LetterAt i) (u : I → ℤ) (hu : cost u ≤ 2^(A*t^b))
    (he : eval (fun j => (e j).value) u = 0) (v : ZMod p) :
    eval (fun j => (e j).clock v) u ∈ Y.group i := by
  have h₀ : localError g H = (2:ℝ)^(Z.board.length+(H+1)+1+1) := by
    rw [Z.relations]
    rfl
  rw [group,relations,h₀]
  exact Active.evaluation (a:=Y.a) (c:=Y.c) Y.sub e u hu he v

#print axioms relation
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
