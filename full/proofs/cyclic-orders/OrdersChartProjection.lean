import OrdersChartRoots
import OrdersChartRestriction

/-! The columns in the short-generator list are the actual error
generators in the row test. The same multiplier applies before
both projections. -/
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
variable {r : ℕ}

def send (o : Fin 6) (A : ListData (fun e : Y.LetterAt (missing o) => e.value) H r)
    (c : (Fin Z.board.count → ℝ) →+ ℝ) (W : Submodule ℝ (Vec A.d)) :=
  (real (c ∘ A.U) W).comp (A.D • c)

theorem projected (o : Fin 6)
    (A : ListData (fun e : Y.LetterAt (missing o) => e.value) H r)
    (c : (Fin Z.board.count → ℝ) →+ ℝ) (W : Submodule ℝ (Vec A.d))
    {X : ZMod p → Vec d} (hc : Y.CoversWord o B s X)
    (hs : 1 ≤ s) (D₀ : ZMod p × ZMod p → Prop) :
    Lawful (step (c ∘ A.U) W) B s (2^(8*H)) (eps k) D₀ (Y.markPoint o) X
      (Y.imageRow o (Y.send o A c W)) := by
  refine Y.lawful o _ hc ?_ hs D₀
  intro e
  have h := Response.words c (A.contains e)
  rw [map_nsmul] at h
  exact Drift.box_close h W

#print axioms projected
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
