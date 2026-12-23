import OrdersPlaneList

/-! Project once for all restrictions of a fixed measured table.
The same submodule and gap work simultaneously for both orientations. -/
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


namespace Columns
variable {Y} {o : Fin 6} (V : Y.Columns o r)

def U : Vec V.list.d := V.enc.encode ∘ V.list.U

def measured (W : Submodule ℝ (Vec V.list.d)) :=
  Y.table o ((real V.U W).comp (V.list.D • V.enc.encode))

def available (N P v : ℕ) (A₀ : Y.Visible u) {C : ℕ}
    (T : Joint.Chart.Data u (2^N) C A₀.X) (W : Submodule ℝ (Vec V.list.d)) :=
  ∀ S : Point (ZMod p) → Prop, (∀ z, S z → Y.domain o z) → eps v ≤ pr S →
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ 2^(12305*P+12305*N) ∧
    ∃ E : ZMod p × ZMod p → Prop, (∀ a b, E (a,b) → Joint.Plane.has S (v+1) a b) ∧
    eps (12307*N) ≤ pr E ∧ Joint.Plane.fit (step V.U W)
      (12305*P+12305*N+(12353*N+8*H+10)) T.fine T.coarse (fun a b => q • V.measured W a b) E

set_option maxHeartbeats 1600000 in
theorem project (A₀ : Y.Visible u)
    (hn : v+1+2*u+10 ≤ P) (hP : 12307*P+2*u+10 ≤ N)
    (hw : 27*N+4 ≤ Z.board.b) (hk : 90*N ≤ k)
    (hL : 2^(3025*N+8*H+7) ≤ L) :
    ∃ W : Submodule ℝ (Vec V.list.d), Gap V.U W L ∧
    ∀ {C : ℕ}, (2^N)^7 ≤ C →
      ∀ T : Joint.Chart.Data u (2^N) C A₀.X, V.available N P v A₀ T W := by
  obtain ⟨W,hW,_⟩ := Drift.quotient V.U (le_trans (by positivity) hL)
  refine ⟨W,hW,?_⟩
  intro C hC T
  exact Y.two_sides o V.list V.enc.encode W hW T hC A₀.lifts A₀.stable A₀.visible
    hn hP hw hk hL

end Columns
#print axioms Columns.project
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
