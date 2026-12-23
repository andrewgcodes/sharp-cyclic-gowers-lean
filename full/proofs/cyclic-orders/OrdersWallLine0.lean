import OrdersWallInput

/-! Evaluate the signed matrix input on axis 0. -/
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

namespace Packet
open NearFour.Anchor (realZ)
open NearFour.Slope (Rep read)
open Joint.Drift (project)
variable {δ : Fin 3 → ℕ} {a R₀ : ℕ}

variable {F₀} {q : Pairs p} {a₀ b₀ : ZMod p}

set_option maxHeartbeats 2000000 in
theorem line0 (h : Legal F₀ g' q) {z : Piece M (g'+e)}
    (he : exactEntry M q 0 a₀ b₀ z) :
    Slots q.ends q.weights (input F₀ ∘ point 0 a₀ b₀) = cast (written F₀ z) := by
  obtain ⟨_,hz,hf,ha,hb,h₁,h₂⟩ := he
  funext j
  rw [block,full_row z j (hf j)]
  fin_cases j
  · erw [hz]
    exact moving q (fun t => Capacity.coordinate F₀.basis t True)
      (M.row.graph.E a₀ b₀) (zero_row h) _
  · erw [ha]
    exact fixed q (Capacity.coordinate F₀.basis a₀ True) (fun t => M.col.graph.E t b₀) h₁
  · erw [hb]
    exact fixed q (Capacity.coordinate F₀.basis b₀ True) (fun t => M.last.graph.E t a₀) h₂

#print axioms line0
end Packet
end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
