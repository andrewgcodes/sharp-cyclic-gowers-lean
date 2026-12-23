import OrdersPlaneRate

/-! The measured table is fixed throughout the two passes.
The second pass may use the larger scale, without any change
to the chart selected for the first. -/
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


set_option maxHeartbeats 2000000 in
theorem two_sides (o : Fin 6)
    (V : ListData (fun e : Y.LetterAt (missing o) => e.value) H r)
    (c : (Fin Z.board.count → ℝ) →+ ℝ) (W : Submodule ℝ (Vec V.d))
    (hW : Gap (c ∘ V.U) W L)
    (T : Joint.Chart.Data u (2^N) C X) (hC : (2^N)^7 ≤ C)
    (hx : Lifts u X) (hst : NearFour.StableGrid u X)
    (hcov : ∀ {B s : ℕ}, 10*((B+1)^5*s) ≤ 2^Z.board.b → ∀ j, Y.CoversWord j B s X)
    (hn : v+1+2*u+10 ≤ P) (hP : 12307*P+2*u+10 ≤ N) (hw : 27*N+4 ≤ Z.board.b) (hk : 90*N ≤ k)
    (hL : 2^(3025*N+8*H+7) ≤ L)
    (S : Point (ZMod p) → Prop) (hs : ∀ z, S z → Y.domain o z) (hp : eps v ≤ pr S) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ 2^(12305*P+12305*N) ∧
    ∃ E : ZMod p × ZMod p → Prop, (∀ a b, E (a,b) → Joint.Plane.has S (v+1) a b) ∧
    eps (12307*N) ≤ pr E ∧ Joint.Plane.fit (step (c ∘ V.U) W)
      (12305*P+12305*N+(12353*N+8*H+10)) T.fine T.coarse
      (fun a b => q • Y.table o ((real (c ∘ V.U) W).comp (V.D • c)) a b) E := by
  have h₁ := Y.one_side (missing o) o rfl V c W hW T hC hx hst hcov hn
    (by omega) hw hk hL
  have h₂ := Y.one_side (missing o) (other o) (same_slot o) V c W hW T hC hx hst hcov hP
    le_rfl hw hk hL
  rw [Y.table_other,Y.domain_other] at h₂
  exact Joint.Plane.extract h₁ h₂ S hs hp

#print axioms two_sides
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
