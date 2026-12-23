import OrdersRemoveLinearLoop

/-! The initial slope costs include the stability
and Freiman cuts on all three entries. These are made only
once before the first removal. -/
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

def initialMass (e m : ℕ) := 12307*Packet.third e m+12*m+12
def initialError (e m a t : ℕ) := Packet.charge e m+(12353*t+8*(3*a+1)+10)
def initialGap (a t : ℕ) := 3025*t+8*(3*a+1)+7
def threshold (B e m a t : ℕ) :=
  max (initialGap a t) (sys B (initialMass e m) m (initialError e m a t) a t)

namespace Le
variable (hp : 1 ≤ N) (he : Le N v₁ v₂) (hm : Le N m₁ m₂)
include hp he hm

theorem first_cost : Le N (Packet.first v₁ m₁) (Packet.first v₂ m₂) :=
  (he.add (hm.mul 2)).add (fixed hp 10)

theorem second_cost : Le N (Packet.second v₁ m₁) (Packet.second v₂ m₂) :=
  (((first_cost hp he hm).mul 12307).add (hm.mul 2)).add (fixed hp 10)

theorem third_cost : Le N (Packet.third v₁ m₁) (Packet.third v₂ m₂) :=
  (((second_cost hp he hm).mul 12307).add (hm.mul 2)).add (fixed hp 10)

theorem mass_cost : Le N (initialMass v₁ m₁) (initialMass v₂ m₂) :=
  (((third_cost hp he hm).mul 12307).add (hm.mul 12)).add (fixed hp 12)

theorem start_cost (ha : Le N a₁ a₂) (ht : Le N t₁ t₂) :
    Le N (initialError v₁ m₁ a₁ t₁) (initialError v₂ m₂ a₂ t₂) :=
  let x := (first_cost hp he hm).mul 12305
  let y := (second_cost hp he hm).mul 12305
  let z := (third_cost hp he hm).mul 12305
  ((x.add y).add z).add (((ht.mul 12353).add (((ha.mul 3).add (fixed hp 1)).mul 8)).add
    (fixed hp 10))

theorem threshold_cost (ha : Le N a₁ a₂) (ht : Le N t₁ t₂) (B : ℕ) :
    Le N (threshold B v₁ m₁ a₁ t₁) (threshold B v₂ m₂ a₂ t₂) :=
  (((ht.mul 3025).add (((ha.mul 3).add (fixed hp 1)).mul 8)).add (fixed hp 7)).maximum
    (sys_cost hp (mass_cost hp he hm) hm (start_cost hp he hm ha ht) ha ht B)

#print axioms mass_cost
#print axioms threshold_cost
end Le
end Rate
end Packet
end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
