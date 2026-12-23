import OrdersMeetChainWidth

/-! The estimate with an explicit rank parameter applies to the actual coarse packet. -/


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

set_option maxHeartbeats 3800000 in
theorem Localized.bounded_word {e₀ m₀ w₀ T₀ c R₀ H₀ v₀ m₁ C₀ s₀ J' : ℕ}
    (h : Q.Localized e₀ m₀ w₀ T₀ c R₀ H₀ v₀ m₁)
    (hJ : H₀ ≤ J') (ht : 2 ≤ t) (hT : Supply.Tables C₀ t s₀)
    (how : ((1+m₀+m₀)*(3*r)+2*R₀)*t ≤ s₀^3)
    (hs : Gain.Ready s₀ t m₀ c r R₀ e₀ J' v₀ m₁) (hk : Gain.rank C₀ s₀+1 ≤ 2^s₀) :
    Q.WithWord e₀ m₀ w₀ T₀ c R₀ J' (C₀*s₀+s₀+(8*v₀+3)) m₁ (Gain.rank C₀ s₀) s₀ := by
  obtain ⟨T,M,d,X,F₁,P₁,hc,U,hh⟩ := h
  obtain ⟨W,hw,hq⟩ := hh J' hJ
  refine ⟨T,M,d,X,F₁,P₁,hc,U,W,hw,Packet.integer_return hq ((show 1 ≤ t by omega).trans hs.size) hk ?_⟩
  intro d' hd
  refine Supply.counts hT (by have := hs.size;omega) ht hs.mass hs.length ?_ hs.cost
  apply (Nat.mul_le_mul_right t hd).trans
  have hd' : 1+d+d ≤ 1+m₀+m₀ := by have := F₁.lifted.size; omega
  exact (Nat.mul_le_mul_right t (Nat.add_le_add (Nat.mul_le_mul_right (3*r) hd') U.rank)).trans how

set_option maxHeartbeats 4100000 in
theorem bounded_word_at {e₀ m₀ w₀ T₀ c R₀ H₀ v₀ m₁ C₀ s₀ J' r₀ : ℕ}
    {Y₀ : Y.Plan u v P N (r₀*t^(b+1)) ((2:ℝ)^l₀)}
    (ht : 2 ≤ t) (hb : 3 ≤ b)
    (h : Y₀.Localized (e₀*t^b) (m₀*t^b) w₀ T₀ (c*t^b) (R₀*t^(2*b+2))
      (H₀*t^b) (v₀*t^b) (m₁*t^b))
    (hJ : H₀ ≤ J') (hs : Gain.allowance m₀ c r₀ R₀ e₀ J' v₀ m₁ ≤ s₀)
    (hT : Supply.Tables C₀ t (s₀*t^b)) (hk : Gain.rank C₀ (s₀*t^b)+1 ≤ 2^(s₀*t^b)) :
    Y₀.WithWord (e₀*t^b) (m₀*t^b) w₀ T₀ (c*t^b) (R₀*t^(2*b+2)) (J'*t^b)
      (C₀*(s₀*t^b)+s₀*t^b+(8*(v₀*t^b)+3)) (m₁*t^b)
      (Gain.rank C₀ s₀*t^(3*b)) (s₀*t^b) := by
  have hk' : Gain.rank C₀ (s₀*t^b) = Gain.rank C₀ s₀*t^(3*b) := by
    rw [Gain.rank,Gain.rank,mul_pow,← pow_mul,mul_comm b 3,mul_assoc]
  rw [← hk']
  have ht' : 1 ≤ t := by omega
  exact h.bounded_word (Nat.mul_le_mul_right _ hJ) ht hT (Supply.room ht' hb hs)
    (Gain.usable ht' (by omega) hs) hk

#print axioms Localized.bounded_word
#print axioms bounded_word_at
end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
