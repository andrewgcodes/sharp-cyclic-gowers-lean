import OrdersRemoveInput

/-! After all coefficients have been selected, place
the mass and error assertions at any larger pair of costs. -/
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

namespace Packet
open Rate (density errorAt Available)
variable {B₀ v₀ m₀ a₀ T₀ c₀ R₀ : ℕ}
  {F₁ : Fresh M X' m' (2^T₀) (2^c₀)} {P₀ : Packet M (g'+e) k}
  {U : Padded.Model (Piece.mixed F₁ P₀.letter) (fun i => (P₀.letter i).sym.out) a₀ R₀}
  {W : Submodule ℝ (Vec U.d)}

variable {v₁ m₁ : ℕ}

set_option maxHeartbeats 3400000 in
theorem Accepted.weaken {S : Axes} (h : Accepted U W S v₀ m₀) (hv : v₀ ≤ v₁) (hm : m₀ ≤ m₁) :
    Accepted U W S v₁ m₁ := by
  obtain ⟨n,hn,hn',B,D₀,hD,hμ,hF,hg,hL,hc,ht⟩ := h
  have h₁ : 1 ≤ 2^0 := le_rfl
  have h₂ : 0+m₀ ≤ m₁ := by omega
  refine ⟨n,hn,hn'.trans (Nat.pow_le_pow_right (by decide) hm),B,D₀,hD,
    (eps_le hv).trans hμ,hF,hg,?_,?_,?_⟩
  · intro i
    simpa only [one_smul] using (hL i).multiply (S:=D₀) (fun _ => id) h₁ h₂
  · intro i hi
    simpa only [one_smul] using (hc i hi).move (S:=D₀) (fun _ => id) h₁ h₂
  intro i hi
  simpa only [one_smul] using (ht i hi).move (S:=D₀) (fun _ => id) h₁ h₂

#print axioms Accepted.weaken
end Packet
end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
