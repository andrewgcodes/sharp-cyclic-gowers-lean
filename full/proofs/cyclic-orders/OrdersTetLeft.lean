import OrdersTetSubset

/-! Change the second input inside its coarse class. The
difference of the first line discrepancies belongs to the
original integral kernel. -/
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
open Joint.Response.Alternating (Killed zero_included)
open NearFour.Slope (alt4 Quad)
open NearFour.Anchor (realZ)


variable {F₀} {q : Point (ZMod p)} {x₀ y₀ : ZMod p}
set_option maxHeartbeats 3500000 in
theorem kernel_left (i : Fin 3)
    (hx : Quad (fun z => faces M i (z,x₀)) q)
    (hy : Quad (fun z => faces M i (z,y₀)) q) (hz : alt4 X' q = 0)
    (he : F₀.basis.coarse x₀ = F₀.basis.coarse y₀) :
    Killed e (Q.roleList i).U
      (alt4 (fun z => complement M i (z,x₀)) q -
        alt4 (fun z => complement M i (z,y₀)) q) := by
  have hf := Alternating.zero ((separate (M:=M) i).2 x₀) hx
  have hg := Alternating.zero ((separate (M:=M) i).2 y₀) hy
  have he' := F₀.old_coarse he
  fin_cases i
  · change Killed e (Q.coefficients 2).list.U
      (alt4 (fun z => M.row.graph.E z x₀) q - alt4 (fun z => M.row.graph.E z y₀) q)
    rw [← M.row.columns]
    exact Alternating.left M.row.graph (Alternating.weaken hx (fun _ h => row_mem h))
      (Alternating.weaken hy (fun _ h => row_mem h)) (zero_included F₀.all.row_left hz)
      he' hf hg
  · change Killed e (Q.coefficients 0).list.U
      (alt4 (fun z => M.col.graph.E z x₀) q - alt4 (fun z => M.col.graph.E z y₀) q)
    rw [← M.col.columns]
    exact Alternating.left M.col.graph (Alternating.weaken hx (fun _ h => col_mem h))
      (Alternating.weaken hy (fun _ h => col_mem h)) (zero_included F₀.all.col_left hz)
      he' hf hg
  · change Killed e (Q.coefficients 1).list.U
      (alt4 (fun z => M.last.graph.E z x₀) q - alt4 (fun z => M.last.graph.E z y₀) q)
    rw [← M.last.columns]
    exact Alternating.left M.last.graph (Alternating.weaken hx (fun _ h => last_mem h))
      (Alternating.weaken hy (fun _ h => last_mem h)) (zero_included F₀.all.last_left hz)
      he' hf hg

#print axioms kernel_left
end Packet
end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
