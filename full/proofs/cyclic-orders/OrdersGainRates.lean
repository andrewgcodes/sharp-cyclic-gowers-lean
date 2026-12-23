import OrdersGainJoint

/-! At bit scale tᵇ the same calculation has integer
rank linear in t³ᵇ and costs linear in tᵇ for density and side bits. -/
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


set_option maxHeartbeats 4100000 in
theorem joint_at {e₀ m₀ w₀ T₀ c R₀ H₀ v₀ m₁ C₀ s₀ J' r₀ : ℕ}
    {Y₀ : Y.Plan u v P N (r₀*t^(b+1)) ((2:ℝ)^l₀)}
    (ht : 1 ≤ t) (hb : 2 ≤ b)
    (h : Y₀.Localized (e₀*t^b) (m₀*t^b) w₀ T₀ (c*t^b) (R₀*t^(2*b+2))
      (H₀*t^b) (v₀*t^b) (m₁*t^b))
    (hJ : H₀ ≤ J') (hs : Gain.allowance m₀ c r₀ R₀ e₀ J' v₀ m₁ ≤ s₀)
    (hT : Gain.Tables C₀ (s₀*t^b)) (hk : Gain.rank C₀ (s₀*t^b)+1 ≤ 2^(s₀*t^b)) :
    Y₀.WithWord (e₀*t^b) (m₀*t^b) w₀ T₀ (c*t^b) (R₀*t^(2*b+2)) (J'*t^b)
      (C₀*(s₀*t^b)+s₀*t^b+(8*(v₀*t^b)+3)) (m₁*t^b)
      (Gain.rank C₀ s₀*t^(3*b)) (s₀*t^b) := by
  have hk' : Gain.rank C₀ (s₀*t^b) = Gain.rank C₀ s₀*t^(3*b) := by
    rw [Gain.rank,Gain.rank,mul_pow,← pow_mul,mul_comm b 3,mul_assoc]
  rw [← hk']
  exact h.joint (Nat.mul_le_mul_right _ hJ) ht hT (Gain.usable ht hb hs) hk

#print axioms joint_at
end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
