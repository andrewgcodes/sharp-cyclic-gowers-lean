import OrdersAlignWord

/-! The integer lifts of all the retained entries have the
true hidden output and the stated bit width. Cancellation of
the old coarse labels is required pair by pair. -/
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
namespace Recorded
variable {o : Fin 6} {S : Point (ZMod p) → Prop}
    {tag : ZMod p → Coeff Q.visible.dim} (R₀ : Q.Recorded o S tag e)
    {d' g' : ℕ} {X' : ZMod p → Vec d'}

set_option maxHeartbeats 1200000 in
theorem second (q : Pairs p) (a : ZMod p)
    (hh : Align.Includes X' R₀.graph.Y) (hw : cost q.weights ≤ 2^g')
    (h : ∀ i, R₀.E (a,q.ends i)) (hx : q.value X' = 0)
    (hc : ∀ j, tag (q.plus j) = tag (q.minus j)) :
    ∃ z : Fin (Q.coefficients o).list.d → ℤ, (∀ i, (z i).natAbs ≤ 2^(g'+e)) ∧
      (∀ i, (z i:ℝ) = Slots q.ends q.weights (R₀.graph.E a) i) ∧
      R₀.mult • Slots q.ends q.weights ((Y.clocks.tasks o).q a) =
        Denom.Exact.ev (Q.coefficients o).list.U z := by
  have h₁ := Align.second q (hh.zero q hx) (R₀.graph.Z a)
  have h₂ := q.matched tag (R₀.base (tag a)) hc
  have he := Activation.original R₀.graph (fun j => (a,q.ends j)) q.weights hw
    (fun i _ => h i) h₁ (fun j => (Y.clocks.tasks o).q a (q.ends j))
    (fun j => R₀.base (tag a) (tag (q.ends j))) R₀.mult
    (fun i _ => (sub_add_cancel _ _).symm) h₂
  rw [R₀.columns] at he
  exact he

set_option maxHeartbeats 1200000 in
theorem first (q : Pairs p) (a : ZMod p)
    (hh : Align.Includes X' R₀.graph.Z) (hw : cost q.weights ≤ 2^g')
    (h : ∀ i, R₀.E (q.ends i,a)) (hx : q.value X' = 0)
    (hc : ∀ j, tag (q.plus j) = tag (q.minus j)) :
    ∃ z : Fin (Q.coefficients o).list.d → ℤ, (∀ i, (z i).natAbs ≤ 2^(g'+e)) ∧
      (∀ i, (z i:ℝ) = Slots q.ends q.weights (fun t => R₀.graph.E t a) i) ∧
      R₀.mult • Slots q.ends q.weights (fun t => (Y.clocks.tasks o).q t a) =
        Denom.Exact.ev (Q.coefficients o).list.U z := by
  have h₁ := Align.first q (hh.zero q hx) (R₀.graph.Y a)
  have h₂ := q.matched tag (fun u => R₀.base u (tag a)) hc
  have he := Activation.original R₀.graph (fun j => (q.ends j,a)) q.weights hw
    (fun i _ => h i) h₁ (fun j => (Y.clocks.tasks o).q (q.ends j) a)
    (fun j => R₀.base (tag (q.ends j)) (tag a)) R₀.mult
    (fun i _ => (sub_add_cancel _ _).symm) h₂
  rw [R₀.columns] at he
  exact he

#print axioms second
#print axioms first
end Recorded
end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
