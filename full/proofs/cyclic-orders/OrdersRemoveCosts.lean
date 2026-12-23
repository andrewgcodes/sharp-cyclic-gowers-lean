import OrdersTrimSlopeRound

/-! The two density cuts and the two transverse color
cuts depend on the initial density and ordinary lift rank
alone. Only the error budget depends on the later cutoff. -/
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

def prev₁ (v n : ℕ) := 2*(v+1+4*n)+3
def prev₂ (v n : ℕ) := 2*(Preserve.loss v (prev₁ v n) n+1+4*n)+3
def firstMeasure (v n : ℕ) := priorLevel v n (prev₁ v n) (prev₂ v n)
def one (B v n : ℕ) := B*(firstMeasure v n+1+1)
def two (B v n : ℕ) := B*(mass₁ (firstMeasure v n) (one B v n)+1+1)
def nextMass (B v n : ℕ) := newMass v n (prev₁ v n) (prev₂ v n) (one B v n) (two B v n)
def nextError (B v n m a t : ℕ) :=
  newError v n (prev₁ v n) (prev₂ v n) (one B v n) (two B v n) m a t

def needK (B v n : ℕ) :=
  max (12*(firstMeasure v n+1+1)+1)
    (max (12*(mass₁ (firstMeasure v n) (one B v n)+1+1)+1) (n+10))
def needC (v n : ℕ) := max (7*(94*prev₁ v n)) (7*(94*prev₂ v n))
def needGap (B v n m a : ℕ) :=
  max (max (2000000*prev₁ v n+m+100) (2000000*prev₂ v n+m+100))
    (max (48*(firstMeasure v n+1+1)+testBits m a+7)
      (48*(mass₁ (firstMeasure v n) (one B v n)+1+1)+testBits m a+7))

end Rate
end Packet
end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
