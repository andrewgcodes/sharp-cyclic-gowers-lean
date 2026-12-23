import OrdersResidueGraph

/-! The first complementary discrepancy is integral. It is
bounded in the original coordinates before multiplication
by the coarse row. -/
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
open Refine (Inside Chosen tags)
open NearFour.Slope (alt4 Quad)
open NearFour.Anchor (realZ)
open TripleSlope (entry companion)
open Alternating (zero_included weaken)
variable {i j : Fin 3} {y z : ZMod p} {q₀ : Point (ZMod p)}
variable {F₀}

set_option maxHeartbeats 2000000 in
include F₀ in
theorem left_integer (i : Fin 3)
    (hy : Quad (fun s => faces M i (s,y)) q₀) (hz : alt4 X' q₀ = 0) :
    ∃ v : Coeff (Q.roleList i).d, (∀ k, (v k).natAbs ≤ 2^(2+e)) ∧
      realZ v = alt4 (fun s => complement M i (s,y)) q₀ := by
  fin_cases i
  · change ∃ v : Coeff (Q.coefficients 2).list.d, (∀ k, (v k).natAbs ≤ 2^(2+e)) ∧
      realZ v = alt4 (fun s => M.row.graph.E s y) q₀
    obtain ⟨v,hv,he,_⟩ := Alternating.along_left M.row.graph y
      (weaken hy (fun _ h => row_mem h)) (zero_included F₀.all.row_left hz)
    exact ⟨v,hv,funext he⟩
  · change ∃ v : Coeff (Q.coefficients 0).list.d, (∀ k, (v k).natAbs ≤ 2^(2+e)) ∧
      realZ v = alt4 (fun s => M.col.graph.E s y) q₀
    obtain ⟨v,hv,he,_⟩ := Alternating.along_left M.col.graph y
      (weaken hy (fun _ h => col_mem h)) (zero_included F₀.all.col_left hz)
    exact ⟨v,hv,funext he⟩
  · change ∃ v : Coeff (Q.coefficients 1).list.d, (∀ k, (v k).natAbs ≤ 2^(2+e)) ∧
      realZ v = alt4 (fun s => M.last.graph.E s y) q₀
    obtain ⟨v,hv,he,_⟩ := Alternating.along_left M.last.graph y
      (weaken hy (fun _ h => last_mem h)) (zero_included F₀.all.last_left hz)
    exact ⟨v,hv,funext he⟩

#print axioms left_integer
end Packet
end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
