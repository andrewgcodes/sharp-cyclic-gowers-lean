import OrdersGainPrepare

/-! An explicit bounded table count suffices at one
selected scale. The integer tuple, pair coefficients and the cut
on the original prime are returned together. -/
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

def WithWord (Q : Y.Plan u v P N r ((2:ℝ)^l₀)) (e m₀ w₀ T₀ c R₀ H₀ v₀ m₁ k₀ s₀ : ℕ) :=
  ∃ T : Joint.Chart.Data u (2^N) ((2^e)^7) Q.visible.X, ∃ M : Q.Tables e T,
  ∃ d : ℕ, ∃ X : ZMod p → Vec d,
    ∃ F₀ : Fresh M X m₀ (2^T₀) (2^c), ∃ P₀ : Packet M (w₀+e) k,
      Packet.Complete F₀ w₀ P₀ ∧
      ∃ U : Padded.Model (Piece.mixed F₀ P₀.letter) (fun i => (P₀.letter i).sym.out) (t^b) (2*R₀),

        ∃ W : Submodule ℝ (Vec U.d), Gap U.B W (2^H₀) ∧
          Packet.IntegerReturn U W v₀ m₁ k₀ s₀

set_option maxHeartbeats 3800000 in
theorem Localized.joint {e₀ m₀ w₀ T₀ c R₀ H₀ v₀ m₁ C₀ s₀ J' : ℕ}
    (h : Q.Localized e₀ m₀ w₀ T₀ c R₀ H₀ v₀ m₁)
    (hJ : H₀ ≤ J') (ht : 1 ≤ t) (hT : Gain.Tables C₀ s₀)
    (hs : Gain.Ready s₀ t m₀ c r R₀ e₀ J' v₀ m₁) (hk : Gain.rank C₀ s₀+1 ≤ 2^s₀) :
    Q.WithWord e₀ m₀ w₀ T₀ c R₀ J' (C₀*s₀+s₀+(8*v₀+3)) m₁ (Gain.rank C₀ s₀) s₀ := by
  obtain ⟨T,M,d,X,F₁,P₁,hc,U,hh⟩ := h
  obtain ⟨W,hw,hq⟩ := hh J' hJ
  refine ⟨T,M,d,X,F₁,P₁,hc,U,W,hw,Packet.integer_return hq (ht.trans hs.size) hk ?_⟩
  intro d' hd
  refine Gain.counts hT (ht.trans hs.size) hs.mass hs.length (hd.trans ?_) hs.cost
  have hd' : 1+d+d ≤ 1+m₀+m₀ := by have := F₁.lifted.size; omega
  exact (Nat.add_le_add (Nat.mul_le_mul_right (3*r) hd') U.rank).trans hs.width

#print axioms Localized.joint
end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
