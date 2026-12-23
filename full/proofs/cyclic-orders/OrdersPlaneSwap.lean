import OrdersPlaneBoth

/-! Swapping the two written inputs of each measured table
leaves the missing coordinate fixed. This preserves the common
column list, completion labels and period projection. -/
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

open Cyclic.Orders.Joint.Activation (ListData)
open Cyclic.Orders.Joint.Catalogue (Lawful Fails)
variable {B s : ℕ} {E G : Type} [NormedAddCommGroup E] [AddCommGroup G]
   {π : E →+ G} {R : ℝ}

def other : Fin 6 → Fin 6 := ![5,3,4,1,2,0]

theorem same_slot (o : Fin 6) : missing (other o) = missing o := by
  fin_cases o <;> rfl

def domain (o : Fin 6) (z : Point (ZMod p)) := Y.markPoint o z.2 z.1

theorem domain_other (o : Fin 6) :
    Y.domain (other o) = Y.domain o ∘ Joint.Plane.trade (ZMod p) := by
  fin_cases o <;> rfl

def table (o : Fin 6) (c : (Fin Z.board.count → ℝ) →+ G) (s t : ZMod p) :=
  c ((Y.clocks.tasks o).q s t)

theorem table_other (o : Fin 6) (c : (Fin Z.board.count → ℝ) →+ G) :
    Y.table (other o) c = Function.swap (Y.table o c) := by
  fin_cases o <;> rfl

#print axioms domain_other
#print axioms table_other
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
