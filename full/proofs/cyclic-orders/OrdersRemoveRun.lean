import OrdersRemoveUniform

/-! State the removal at one index using the scheduled
mass and error. The choice of the axis is explicit. -/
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

set_option maxHeartbeats 3600000 in
theorem one_axis (hh : Available p d U.d B₀ v₀ m' m₀ a₀ T₀ c₀ L)
    (hc : Complete F₁ g' P₀) (hg : 3 ≤ g') (hl : Gap U.B W L)
    (i : Fin 3) {S : Axes} (hi : i ∉ S)
    (h : Accepted U W S (Rate.density B₀ v₀ m' i) (errorAt B₀ v₀ m' m₀ a₀ T₀ i)) :
    Accepted U W (insert i S) (Rate.density B₀ v₀ m' (i.val+1))
      (errorAt B₀ v₀ m' m₀ a₀ T₀ (i.val+1)) := by
  rw [Rate.density,Rate.errorAt]
  exact h.peel hi hc hg hl (hh.at_axis i)

set_option maxHeartbeats 5000000 in
theorem all_three (hh : Available p d U.d B₀ v₀ m' m₀ a₀ T₀ c₀ L)
    (hc : Complete F₁ g' P₀) (hg : 3 ≤ g') (hl : Gap U.B W L)
    (h : Accepted U W ∅ v₀ m₀) :
    Accepted U W univ (Rate.density B₀ v₀ m' 3) (errorAt B₀ v₀ m' m₀ a₀ T₀ 3) := by
  have h₀ := one_axis hh hc hg hl 0 (S:=∅) (by decide) h
  have h₁ := one_axis hh hc hg hl 1 (S:=insert 0 ∅) (by decide) h₀
  have h₂ := one_axis hh hc hg hl 2 (S:=insert 1 (insert 0 ∅)) (by decide) h₁
  rw [show (univ : Axes) = insert 2 (insert 1 (insert 0 ∅)) by decide]
  exact h₂

#print axioms one_axis
#print axioms all_three
end Packet
end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
