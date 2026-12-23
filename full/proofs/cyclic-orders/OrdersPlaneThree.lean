import OrdersPlanePass

/-! The three columns excluded by the three mixed terms are
labelled 0, 1 and 2, respectively. Use the orientations
102, 012 and 021, so that the table arguments are in the
original order in all cases. -/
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

def common (T : Joint.Chart.Data u (2^N) C Q.visible.X)
    (M₀ M₁ M₂ : Stage H u) (S : Point (ZMod p) → Prop) :=
  (∀ z, S z → Y.Domain z) ∧
  Q.Holds 2 S T.coarse M₀.scale (M₀.width l₀) ∧
  Q.Holds 0 S T.coarse M₁.scale (M₁.width l₀) ∧
  Q.Holds 1 S T.coarse M₂.scale (M₂.width l₀)

set_option maxHeartbeats 3000000 in
theorem three (M₀ M₁ M₂ : Stage H u) (hr : r ≤ 2^u)
    (ha : Allowed M₀ p t b K Z.board.b k l₀ C)
    (hb : Allowed M₁ p t b K Z.board.b k l₀ C)
    (hc : Allowed M₂ p t b K Z.board.b k l₀ C)
    (h₁ : M₀.output ≤ M₁.v) (h₂ : M₁.output ≤ M₂.v)
    (T : Joint.Chart.Data u (2^N) C Q.visible.X)
    (E₀ : Point (ZMod p) → Prop) (hs : ∀ z, E₀ z → Y.Domain z)
    (hp : eps M₀.v ≤ pr E₀) :
    ∃ S, (∀ z, S z → E₀ z) ∧ eps M₂.output ≤ pr S ∧ Q.common T M₀ M₁ M₂ S := by
  obtain ⟨S₀,h₀,d₀,e₀⟩ := Q.pass M₀ hr ha T 2 E₀ hs hp
  obtain ⟨S₁,h₃,d₁,e₁⟩ := Q.pass M₁ hr hb T 0 S₀ (fun _ h => hs _ (h₀ _ h))
    ((eps_le h₁).trans d₀)
  obtain ⟨S₂,h₄,d₂,e₂⟩ := Q.pass M₂ hr hc T 1 S₁ (fun _ h => hs _ (h₀ _ (h₃ _ h)))
    ((eps_le h₂).trans d₁)
  have ht (z) (hz : S₂ z) : S₀ z := h₃ z (h₄ z hz)
  exact ⟨S₂,fun _ h => h₀ _ (ht _ h),d₂,fun _ h => hs _ (h₀ _ (ht _ h)),e₀.mono Q ht,
    e₁.mono Q h₄,e₂⟩

#print axioms three
end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
