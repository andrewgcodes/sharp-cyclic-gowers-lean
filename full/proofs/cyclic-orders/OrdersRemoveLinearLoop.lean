import OrdersRemoveLinearTotal

/-! Propagate the comparison through the exact number
of removals. The same bound on the supremum covers any
of the three assigned indices. -/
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
namespace Rate
variable {a₁ a₂ v₁ v₂ n₁ n₂ m₁ m₂ t₁ t₂ N : ℕ}

namespace Le
variable (hp : 1 ≤ N) (hv : Le N v₁ v₂) (hn : Le N n₁ n₂)
include hp hv hn

theorem density_cost (B i : ℕ) :
    Le N (density B v₁ n₁ i) (density B v₂ n₂ i) := by
  induction i with
  | zero => exact hv
  | succ i ih => exact next_mass hp ih hn B

theorem error_cost (hm : Le N m₁ m₂) (ha : Le N a₁ a₂) (ht : Le N t₁ t₂)
    (B i : ℕ) : Le N (errorAt B v₁ n₁ m₁ a₁ t₁ i) (errorAt B v₂ n₂ m₂ a₂ t₂ i) := by
  induction i with
  | zero => exact hm
  | succ i ih => exact next_error hp (density_cost hp hv hn B i) hn ih ha ht B

omit hp hv hn in
theorem three {f g : Fin 3 → ℕ} (h : ∀ i, Le N (f i) (g i)) :
    Le N (Finset.univ.sup f) (Finset.univ.sup g) := by
  refine Finset.sup_le fun i hi => ?_
  exact (show f i ≤ g i*N from h i).trans (Nat.mul_le_mul_right _ (Finset.le_sup hi))

theorem stack_cost (B : ℕ) :
    Le N (stack B v₁ n₁) (stack B v₂ n₂) :=
  three (fun i => base hp (density_cost hp hv hn B i) hn B)

theorem cutoff_cost (B : ℕ) :
    Le N (cutoff B v₁ n₁) (cutoff B v₂ n₂) :=
  three (fun i => cutoff_scale hp (density_cost hp hv hn B i) hn)

theorem sys_cost (hm : Le N m₁ m₂) (ha : Le N a₁ a₂) (ht : Le N t₁ t₂)
    (B : ℕ) : Le N (sys B v₁ n₁ m₁ a₁ t₁) (sys B v₂ n₂ m₂ a₂ t₂) :=
  three (fun i => gap hp (density_cost hp hv hn B i) hn
    (error_cost hp hv hn hm ha ht B i) ha B)

#print axioms density_cost
#print axioms error_cost
#print axioms sys_cost
end Le
end Rate
end Packet
end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
