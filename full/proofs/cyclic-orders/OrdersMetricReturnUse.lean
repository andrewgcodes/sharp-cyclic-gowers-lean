import OrdersMetricReturnThreshold

/-! The output of the integer dictionary step can
be used directly. The fine-coordinate dimension and the
existing hidden rank bound pay for the product group. -/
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


set_option maxHeartbeats 3200000 in
theorem WithWord.attach {m₀ w₀ T₀ c R₀ H₀ v₀ k₀ s₀ a₁ w₁ J₀ : ℕ}
    (h : Q.WithWord e (m₀*t^b) w₀ T₀ c (R₀*t^(2*b+2)) H₀ v₀ m₁ k₀ s₀)
    (hp : PairAt p v₀ m₁ a₁ w₁ (J₀*t^(3*b+2))) (hj : m₀*(2*R₀) ≤ J₀) :
    Q.WithPairs e (m₀*t^b) w₀ T₀ c (R₀*t^(2*b+2)) H₀ w₁ m₁ k₀ s₀ a₁ := by
  apply h.read hp
  calc _ = m₀*(2*R₀)*t^(3*b+2) := by
         rw [show 3*b+2 = b+(2*b+2) by omega,pow_add t b];ring
       _ ≤ _ := Nat.mul_le_mul_right _ hj

#print axioms WithWord.attach
end Plan
end Return.Anchored

end Cyclic.Orders.Joint.Response
end
