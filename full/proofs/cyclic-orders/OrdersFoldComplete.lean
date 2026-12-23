import OrdersFoldRate

/-! Choose the final cutoff before the modulus, with all
costs on the measured word family stated on the same scale. -/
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

def recovered (Q : Y.Plan u v P N r ((2:ℝ)^l₀)) (e m₀ w₀ j₀ R₀ : ℕ) :=
  10*2^w₀ ≤ 2^w ∧
  ∃ T : Joint.Chart.Data u (2^N) ((2^e)^7) Q.visible.X, ∃ M : Q.Tables e T,
  ∃ d : ℕ, ∃ X : ZMod p → Vec d, ∀ K' C' : ℕ,
    2 ≤ K' → K'^7 ≤ C' → 2^m₀ ≤ K' → C'^9 ≤ 2^(j₀*t^b) →
    ∃ F₀ : Fresh M X m₀ K' C', ∃ P₀ : Packet M (w₀+e) k,
      Packet.Complete F₀ w₀ P₀ ∧ Packet.Modeled (g':=w₀) F₀ (t^b) (2*R₀) P₀

set_option maxHeartbeats 2400000 in
theorem recover {m₀ w₀ j₀ R₀ : ℕ} {L : ℕ → ℕ} (hj : 1 ≤ j₀)
    (ha : Admissible (t^b) r (L j₀) R₀ t)
    (h : Q.accepts e m₀ w₀ (320*t^b) L) : Q.recovered e m₀ w₀ j₀ R₀ := by
  obtain ⟨h₀,T₀,M₀,d,X₀,h₁⟩ := h
  refine ⟨h₀,T₀,M₀,d,X₀,?_⟩
  intro K' C' hk hc hK hC
  obtain ⟨F₀,h₂⟩ := h₁ K' C' hk hc hK
  obtain ⟨P₀,h₃⟩ := h₂ j₀ hj hC
  exact ⟨F₀,P₀,h₃.all,Packet.model F₀ h₃ ha.pos ha.bits ha.loss ha.labels ha.rank
    ha.total ha.padding⟩

#print axioms recover
end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
