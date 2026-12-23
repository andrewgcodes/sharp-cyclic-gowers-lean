import OrdersActivationMark
import OrdersActivationReturn
import OrdersFiveEndpoints
import OrdersCatalogueRestriction

/-! The actual anchored domain supplies a per-word exception
bound. A fixed row label either has low support or contributes
an actual activated letter. The test uses both original
reference planes and all ten endpoints, including repetitions. -/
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

def markPoint (o : Fin 6) (u : ZMod p × ZMod p) (z : ZMod p) :=
  Y.Domain ((Y.clocks.tasks o).order (u.1,u.2,z))

def CoversWord (o : Fin 6) (B s : ℕ) (X : ZMod p → Vec d) :=
  ∀ q : Pairs p, (∀ i, (q.weight i).natAbs ≤ (B+1)^5*s) → q.value X = 0 →
    (Y.clocks.tasks o).valid (q.ends,q.weights) ∧ q.value (Y.pair.Z o) = 0

def imageRow (o : Fin 6) (L : (Fin Z.board.count → ℝ) →+ G)
    (u : ZMod p × ZMod p) (z : ZMod p) := L ((Y.clocks.tasks o).q u.1 z)

theorem read_letter (o : Fin 6) (L : (Fin Z.board.count → ℝ) →+ G)
    {X : ZMod p → Vec d} (hc : Y.CoversWord o B s X)
    (q : Pairs p) (hw : ∀ i, (q.weight i).natAbs ≤ (B+1)^5*s)
    (he : q.value X = 0) (a c : ZMod p)
    (hs : ∀ i, Y.markPoint o (a,c) (q.ends i))
    (hr : eps k ≤ pr (Star (Y.E ∘ (Y.clocks.tasks o).order) a (q.ends,q.weights))) :
    ∃ e : Y.LetterAt (missing o), q.value (Y.imageRow o L (a,c)) = L e.value := by
  obtain ⟨hv,hz⟩ := hc q hw he
  have ho : Y.Often o a (q.ends,q.weights) := ⟨(q.evaluation _).trans hz,hr⟩
  let e := Y.mark o a c (q.ends,q.weights) hv q.mass hs ho
  refine ⟨e,?_⟩
  change q.value (L ∘ ((Y.clocks.tasks o).q a)) =
    L (Slots q.ends q.weights ((Y.clocks.tasks o).q a))
  rw [q.evaluation,Pairs.value,Pairs.value]
  simp only [Function.comp_apply,map_sum,map_zsmul,map_sub]

#print axioms read_letter
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
