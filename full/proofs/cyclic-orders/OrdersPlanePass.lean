import OrdersPlanePreserve

/-! One pass on the current triple set. The output domain
is nested inside the input and the coarse tuple is unchanged. -/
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

def Allowed (M : Stage H u) (p : ℕ) [NeZero p] (t b K j k l C : ℕ) :=
  probeCost K t b ≤ M.v ∧ 27*M.N+4 ≤ j ∧ 90*M.N ≤ k ∧
    M.bits ≤ l ∧ (2^M.cut)^7 ≤ C ∧ M.LiftsAt p

set_option maxHeartbeats 3500000 in
theorem pass (M : Stage H u) (hr : r ≤ 2^u)
    (ha : Allowed M p t b K Z.board.b k l₀ C)
    (T : Joint.Chart.Data u (2^N) C Q.visible.X)
    (o : Fin 6) (S : Point (ZMod p) → Prop)
    (hs : ∀ z, S z → Y.Domain z) (hp : eps M.v ≤ pr S) :
    ∃ S', (∀ z, S' z → S z) ∧ eps M.output ≤ pr S' ∧
      Q.Holds o S' T.coarse M.scale (M.width l₀) := by
  obtain ⟨hρ,hw,hk,hL,hC,h₁,h₂⟩ := ha
  let Q' := Q.resize hρ M.first M.second hw hk (M.before.trans hL)
  have hK : 2 ≤ 2^M.N := Nat.le_self_pow (Nat.ne_of_gt M.large.1) _
  have hc : (2^M.N)^7 ≤ C := (Nat.pow_le_pow_left
    (Nat.pow_le_pow_right (by decide) M.large.2.2) 7).trans hC
  let T' : Joint.Chart.Data u (2^M.N) C Q'.visible.X :=
    T.later hK hc (Nat.pow_le_pow_right (by decide) M.large.2.1) Q.visible.lifts
  have hh := Q'.ready hr M.third hL h₁ h₂ hC T' o (S ∘ Y.turn o)
    (fun z hz => hs _ hz) (hp.trans_eq (Cube.pr_equiv (Y.turn o) S).symm)
  exact Q'.restore hh

#print axioms pass
end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
