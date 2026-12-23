import OrdersPlaneSwap

/-! The orientation is separated from the common slot index.
A single linear readout can therefore be used for both fits. -/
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
open NearFour.ShortGrid (Coeff)
open NearFour.Slope (Gap)
variable {r u v C N P : ℕ} {X : ZMod p → Vec d} {L : ℝ}


set_option maxHeartbeats 1500000 in
theorem one_side (i : Fin 3) (o : Fin 6) (hi : missing o = i)
    (V : ListData (fun e : Y.LetterAt (i) => e.value) H r)
    (c : (Fin Z.board.count → ℝ) →+ ℝ) (W : Submodule ℝ (Vec V.d))
    (hW : Gap (c ∘ V.U) W L)
    (T : Joint.Chart.Data u (2^N) C X) (hC : (2^N)^7 ≤ C)
    (hx : Lifts u X) (hst : NearFour.StableGrid u X)
    (hcov : ∀ {B s : ℕ}, 10*((B+1)^5*s) ≤ 2^Z.board.b → ∀ j, Y.CoversWord j B s X)
    (hn : v+2*u+10 ≤ P) (hP : P ≤ N) (hw : 27*N+4 ≤ Z.board.b) (hk : 90*N ≤ k)
    (hL : 2^(3025*N+8*H+7) ≤ L)
    : Joint.Plane.Fits (step (c ∘ V.U) W) P (12353*N+8*H+10) v T.fine T.coarse
        (Y.table o ((real (c ∘ V.U) W).comp (V.D • c))) (Y.domain o) := by
  subst i
  exact fun _ hs hp => Y.fitted_rate o V c W hW T hC hx hst hcov hn hP hw hk hL _ hs hp

#print axioms one_side
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
