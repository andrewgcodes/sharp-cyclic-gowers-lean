import OrdersAlignRecorded

/-! One common record and three oriented pair tables. -/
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

structure Tables (e : ℕ) (T : Joint.Chart.Data u (2^N) C Q.visible.X) where
  S : Point (ZMod p) → Prop
  sub : ∀ z, S z → Y.Domain z
  pop : eps e ≤ pr S
  row : Q.Recorded 2 S T.coarse e
  col : Q.Recorded 0 S T.coarse e
  last : Q.Recorded 1 S T.coarse e

theorem tables {e : ℕ} (h : Q.Uniform e) (C : ℕ) (hc : (2^e)^7 ≤ C) :
    ∃ T : Joint.Chart.Data u (2^N) C Q.visible.X, Nonempty (Q.Tables e T) := by
  obtain ⟨T,S,hp,hs,h₀,h₁,h₂⟩ := h C hc
  exact ⟨T,⟨⟨S,hs,hp,Classical.choice (record h₀),Classical.choice (record h₁),
    Classical.choice (record h₂)⟩⟩⟩

variable {Q} {e : ℕ} {T : Joint.Chart.Data u (2^N) C Q.visible.X} (M : Q.Tables e T)

theorem Tables.support (a b c : ZMod p) (h : M.S (a,b,c)) :
    M.row.E (b,c) ∧ M.col.E (a,c) ∧ M.last.E (a,b) :=
  ⟨M.row.sub b c a h,M.col.sub a c b h,M.last.sub a b c h⟩

#print axioms tables
#print axioms Tables.support
end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
