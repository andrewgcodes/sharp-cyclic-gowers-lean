import OrdersRemoveLinear

/-! The next density coefficient and both chart bounds
scale linearly, including before the comparison base is fixed. -/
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

theorem w₁ : Le N (prev₁ v₁ n₁) (prev₁ v₂ n₂) :=
  (((hv.add (fixed hp 1)).add (hn.mul 4)).mul 2).add (fixed hp 3)

theorem w₂ : Le N (prev₂ v₁ n₁) (prev₂ v₂ n₂) :=
  ((((loss hp hv hn (w₁ hp hv hn)).add (fixed hp 1)).add (hn.mul 4)).mul 2).add (fixed hp 3)

theorem first : Le N (firstMeasure v₁ n₁) (firstMeasure v₂ n₂) :=
  loss hp (loss hp hv hn (w₁ hp hv hn)) hn (w₂ hp hv hn)

theorem b₁ (B : ℕ) : Le N (one B v₁ n₁) (one B v₂ n₂) :=
  (((first hp hv hn).add (fixed hp 1)).add (fixed hp 1)).mul B

theorem later (B : ℕ) :
    Le N (mass₁ (firstMeasure v₁ n₁) (one B v₁ n₁))
      (mass₁ (firstMeasure v₂ n₂) (one B v₂ n₂)) :=
  mass hp (first hp hv hn) (b₁ hp hv hn B)

theorem b₂ (B : ℕ) : Le N (two B v₁ n₁) (two B v₂ n₂) :=
  (((later hp hv hn B).add (fixed hp 1)).add (fixed hp 1)).mul B

theorem next_mass (B : ℕ) : Le N (nextMass B v₁ n₁) (nextMass B v₂ n₂) :=
  mass hp (later hp hv hn B) (b₂ hp hv hn B)

theorem base (B : ℕ) : Le N (needK B v₁ n₁) (needK B v₂ n₂) :=
  let h := fun {x y : ℕ} (h : Le N x y) =>
    (((h.add (fixed hp 1)).add (fixed hp 1)).mul 12).add (fixed hp 1)
  (h (first hp hv hn)).maximum ((h (later hp hv hn B)).maximum (hn.add (fixed hp 10)))

theorem cutoff_scale : Le N (needC v₁ n₁) (needC v₂ n₂) :=
  (((w₁ hp hv hn).mul 94).mul 7).maximum (((w₂ hp hv hn).mul 94).mul 7)

#print axioms next_mass
#print axioms base
#print axioms cutoff_scale
end Le
end Rate
end Packet
end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
