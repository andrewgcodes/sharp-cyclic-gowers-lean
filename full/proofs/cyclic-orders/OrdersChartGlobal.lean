import OrdersChartTests

/-! One regular lift stack suffices at all six roles. In
particular later denominator bounds can vary while the stack
is fixed. -/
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
open NearFour (StableGrid)

def testCost (Z : Return H m n l w g x j D F) (K t b : ℕ) :=
  6*(Z.board.n+Z.board.n+Z.board.l+1 + K*t^b)

theorem simultaneous_charts :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ u : ℕ, 2 ≤ u → ∃ R : ℕ, ∀ {p : ℕ} [Fact (Nat.Prime p)],
    R ≤ p → ∀ {H m n l w g x j k A J K t b : ℕ}
      {D : Point (ZMod p) → Prop} {F : Point (ZMod p) → ℝ}
      {Z : Return H m n l w g x j D F} (Y : Z.Anchored k A J K t b),
    testCost Z K t b ≤ u →
    ∃ d : ℕ, ∃ X : ZMod p → Vec d, Lifts (C*u) X ∧ StableGrid (C*u) X ∧
      ∀ {B s : ℕ}, 10*((B+1)^5*s) ≤ 2^Z.board.b → ∀ o, Y.CoversWord o B s X := by
  obtain ⟨C,hC,h⟩ := Tests.stable
  refine ⟨C,hC,fun u hu => ?_⟩
  obtain ⟨R,hR⟩ := h u hu
  refine ⟨R,?_⟩
  intro p _ hp H m n l w g x j k A J K t b D F Z Y he
  obtain ⟨d,X,hx,ha⟩ := Y.all_tests
  obtain ⟨d',X',hz,hs,ht⟩ := hR hp (Q:=fun q => ∀ o, Y.Required o q) ⟨d,X,hx.mono he,ha⟩
  exact ⟨d',X',hz,hs,fun {_ _} hc => Y.covers ht hc⟩

#print axioms simultaneous_charts
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
