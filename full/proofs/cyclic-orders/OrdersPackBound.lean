import OrdersPackUnion

/-! Every packet on the chosen chart has enough short padding.
The exponent depends on the three hidden widths. -/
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


namespace Plan
variable {Y}
open Cyclic.Orders.Joint.Scale (paired density pairCost pairError AffineAt Budget
    remaining cutoffBits metricBits totalBits errorBits secondCost)
variable {m₁ m₂ l₀ i₀ : ℕ}
open Cyclic.Orders.Joint.Response.Board.Chosen.Clocks (probeCost)
variable {v' P' N' : ℕ} (Q : Y.Plan u v P N r ((2:ℝ)^l₀))
open Align (Includes Clock)
variable {Q} {e : ℕ} {T : Joint.Chart.Data u (2^N) C Q.visible.X} (M : Q.Tables e T)
open Denom.Exact (ev)
open Joint.Activation (outer)
variable {M} {m' K' C' g' : ℕ} {X' : ZMod p → Vec d}
  (F₀ : Fresh M X' m' K' C')
open Joint.Capacity (repeats)
variable {h : ℕ}
open Capacity (price columnCost)

def Packet.dim (Q : Y.Plan u v P N r ((2:ℝ)^l₀)) (i : Fin 3) := (Q.roleList i).d

theorem Packet.padding (P₀ : Packet M g' h)
    {l q : ℕ} (hc : C'^9 ≤ 2^l) :
    let y := Piece.mixed F₀ P₀.letter
    ∃ S : Finset (P₀.I → ℤ), (∀ w ∈ S, cost w ≤ 3*((∑ i, Packet.dim Q i)*2)) ∧
      Set.InjOn (eval y) (S : Set (P₀.I → ℤ)) ∧
      ∀ W : Finset (P₀.I → ℤ), (∀ w ∈ W, cost w ≤ 2^q) →
        (W.image (eval y)).card ≤ S.card *
          2^((h+Capacity.price (Packet.dim Q) g'+columnCost d m' (q+g') l)*(∑ i, Packet.dim Q i)) := by
  exact Capacity.repeated_ratio (H:=q) (k:=h) (d:=Packet.dim Q)
    (x:=fun i j => (P₀.letter j).sym.y i) (ok:=fun i j => (P₀.letter j).full i)
    (y:=fun i j => (P₀.letter j).z i)
    F₀.basis F₀.lifted hc F₀.move (fun i j => (P₀.letter j).bounded i) P₀.plenty

#print axioms Packet.padding
end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
