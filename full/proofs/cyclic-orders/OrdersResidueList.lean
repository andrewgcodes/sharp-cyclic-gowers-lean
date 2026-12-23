import OrdersResidueBound

/-! Use the integral unit matrices as a single list of
generators. The list is shared across every line direction. -/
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
open Refine (Inside Chosen tags)
open NearFour.Slope (alt4 Quad)
open NearFour.Anchor (realZ)
open TripleSlope (entry companion)
open Alternating (zero_included weaken)
variable {i j : Fin 3} {y z : ZMod p} {q₀ : Point (ZMod p)}
variable {F₀}

variable {δ : Fin 3 → ℕ} {G₀ : Type} [AddCommGroup G₀]

def cells (L : Mixed d δ →+ G₀) (a : Cells d δ) :=
  L (unit δ a.1 a.2.1 a.2.2)

def list (L : Mixed d δ →+ G₀) := cells L ∘ (Fintype.equivFin (Cells d δ)).symm

theorem in_list (L : Mixed d δ →+ G₀) {v : Mixed d δ} (hv : ∀ i r k, (v i r k).natAbs ≤ 2^h) :
    IBox h (list L) (L v) := by
  let f := fun a : Cells d δ => v a.1 a.2.1 a.2.2
  have he : L v = ∑ a, f a • cells L a := by
    conv_lhs => rw [← expand v]
    rw [Fintype.sum_sigma]
    simp only [Fintype.sum_prod_type,map_sum,map_zsmul,cells,f]
  rw [he]
  exact Menu.layout _ _ (fun i => hv _ _ _)

theorem cells_count (Q : Y.Plan u v P N r ((2:ℝ)^l₀)) :
    Fintype.card (Cells d (dim Q)) ≤ (1+d+d)*(3*r) := by
  unfold Cells
  rw [Fintype.card_sigma]
  simp only [Fintype.card_prod,Fintype.card_fin,← mul_sum]
  exact Nat.mul_le_mul_left _ (dim_le (Q:=Q))

#print axioms in_list
#print axioms cells_count
end Packet
end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
