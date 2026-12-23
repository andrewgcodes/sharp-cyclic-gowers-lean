import OrdersRemoveWeaken

/-! A uniform bound at the parameter scale before
choosing the prime or the input signal. -/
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

def totalDensity (B e m : ℕ) := density B (initialMass e m) m 3
def totalError (B e m a t : ℕ) :=
  errorAt B (initialMass e m) m (initialError e m a t) a t 3
def totalBase (B e m : ℕ) := stack B (initialMass e m) m
def totalCutoff (B e m : ℕ) := cutoff B (initialMass e m) m

theorem total (B e m t : ℕ) (h : 1 ≤ N) :
    totalBase B (e*N) (m*N) ≤ totalBase B e m*N ∧
    totalCutoff B (e*N) (m*N) ≤ totalCutoff B e m*N ∧
    threshold B (e*N) (m*N) N (t*N) ≤ threshold B e m 1 t*N ∧
    totalDensity B (e*N) (m*N) ≤ totalDensity B e m*N ∧
    totalError B (e*N) (m*N) N (t*N) ≤ totalError B e m 1 t*N := by
  have he := Le.same e N
  have hm := Le.same m N
  have ht := Le.same t N
  have ha : Le N N 1 := (one_mul N).symm.le
  have hv := Le.mass_cost h he hm
  exact ⟨Le.stack_cost h hv hm B,Le.cutoff_cost h hv hm B,
    Le.threshold_cost h he hm ha ht B,Le.density_cost h hv hm B 3,
    Le.error_cost h hv hm (Le.start_cost h he hm ha ht) ha ht B 3⟩

#print axioms total
end Rate
end Packet
end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
