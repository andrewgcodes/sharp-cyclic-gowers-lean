import OrdersRemoveLinearInput

/-! The entry cost comes directly from the simultaneous
fit. Select a gap only after the initial density and error
schedule have been determined. -/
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

open Rate (initialMass initialError initialGap threshold)

set_option maxHeartbeats 4800000 in
theorem begin_axes {q₀ : ℕ} (h : Balanced U q₀)
    (hg : Gap U.B W ((2:ℝ)^q₀)) (hF : Separate3 D F) :
    Accepted U W ∅ (initialMass e m') (initialError e m' a₀ T₀) := by
  obtain ⟨q,hq,hq',S,hS,hp,hh⟩ := h W hg
  exact start U W hF hq (hq'.trans (Nat.pow_le_pow_right (by decide)
    (Nat.le_add_right _ _))) hS hp hh

set_option maxHeartbeats 5600000 in
theorem run_axes {q₀ : ℕ} (h : ∀ q : ℕ, initialGap a₀ T₀ ≤ q → Balanced U q)
    (hg : Gap U.B W ((2:ℝ)^q₀)) (hF : Separate3 D F)
    (hc : Complete F₁ g' P₀) (hw : 3 ≤ g')
    (hR : d*U.d ≤ 2^initialMass e m')
    (hK : Rate.stack B₀ (initialMass e m') m' ≤ T₀)
    (hC : 7*T₀ ≤ c₀) (hC' : Rate.cutoff B₀ (initialMass e m') m' ≤ c₀)
    (hL : Rate.threshold B₀ e m' a₀ T₀ ≤ q₀)
    (hA : Rate.All p B₀ (initialMass e m') m') :
    Accepted U W univ (Rate.density B₀ (initialMass e m') m' 3)
      (errorAt B₀ (initialMass e m') m' (initialError e m' a₀ T₀) a₀ T₀ 3) := by
  have h₀ := begin_axes (h q₀ (le_of_max_le_left hL)) hg hF
  have h₁ : Available p d U.d B₀ (initialMass e m') m' (initialError e m' a₀ T₀) a₀ T₀ c₀
      (2^q₀) :=
    ⟨F₁.lifted.size,hR,hK,hC,hC',pow_le_pow_right₀ (by norm_num) (le_of_max_le_right hL),hA⟩
  exact all_three h₁ hc hw hg h₀

#print axioms begin_axes
#print axioms run_axes
end Packet
end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
