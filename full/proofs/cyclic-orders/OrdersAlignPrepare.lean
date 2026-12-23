import OrdersAlignDossier

/-! The final ordinary stack is chosen before its scale,
retains the old coarse positions, and carries a genuine clock.
No hidden width is charged to the ordinary lift budget. -/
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

def Extended (m : ℕ) :=
  ∃ d : ℕ, ∃ X : ZMod p → Vec d, ∀ K C : ℕ,
    2 ≤ K → K^7 ≤ C → 2^m ≤ K → Nonempty (Fresh M X m K C)

set_option maxHeartbeats 1600000 in
theorem new_chart :
    ∃ b₀ : ℕ, 1 ≤ b₀ ∧ ∀ j ≥ 2, ∃ R : ℕ, ∀ {p : ℕ} [Fact (Nat.Prime p)],
      R ≤ p → ∀ {H m n l w g x k a f J K t b : ℕ}
      {D : Point (ZMod p) → Prop} {F : Point (ZMod p) → ℝ}
      {Z : Return H m n l w g x f D F} {Y : Z.Anchored k a J K t b}
      {u v P N r l₀ e C : ℕ} {Q : Y.Plan u v P N r ((2:ℝ)^l₀)}
      {T : Joint.Chart.Data u (2^N) C Q.visible.X} (M : Q.Tables e T),
      ∀ s : ℕ, u ≤ s → C^9 ≤ 2^s → u+s+6*e ≤ j → Extended M (b₀*j) := by
  obtain ⟨b₀,hb,h⟩ := Align.complete
  refine ⟨b₀,hb,fun j hj => ?_⟩
  obtain ⟨R,hR⟩ := h j hj
  refine ⟨R,?_⟩
  intro p _ hp H m n l w g x k a f J K t b D F Z Y u v P N r l₀ e C Q T M s hu hc hs
  obtain ⟨d,X,hX,he⟩ := prepare_entries M hu hc
  obtain ⟨d',X',hz,hst,h₀,ht⟩ := hR hp X (hX.mono hs)
  refine ⟨d',X',?_⟩
  intro L B hL hB hk
  obtain ⟨A₀⟩ := Joint.Chart.chart hL hB hk hz
  exact ⟨⟨hz,hst,ht,Entries.trans M he h₀,A₀,
    hL.trans ((Nat.le_self_pow (by decide) _).trans hB)⟩⟩

#print axioms new_chart
end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
