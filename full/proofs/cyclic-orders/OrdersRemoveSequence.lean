import OrdersRemovePrime

/-! The three iterations use the same ordinary stack.
Mass losses have no dependence on the coordinate radii,
the lift errors or the period gap. -/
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
variable {B₀ v₀ n₀ m₀ a₀ T₀ c₀ R₀ : ℕ}

def density (B v n : ℕ) : ℕ → ℕ
  | 0 => v
  | i+1 => nextMass B (density B v n i) n

def errorAt (B v n m a t : ℕ) : ℕ → ℕ
  | 0 => m
  | i+1 => nextError B (density B v n i) n (errorAt B v n m a t i) a t

theorem density_le (B v n i : ℕ) : v ≤ density B v n i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => exact ih.trans (grows _ _ _)

def All (p B v n : ℕ) [NeZero p] :=
  ∀ i : Fin 3, Requests p B (density B v n i) n

def stack (B v n : ℕ) :=
  Finset.univ.sup (fun i : Fin 3 => needK B (density B v n i) n)

def cutoff (B v n : ℕ) :=
  Finset.univ.sup (fun i : Fin 3 => needC (density B v n i) n)

def sys (B v n m a t : ℕ) :=
  Finset.univ.sup (fun i : Fin 3 =>
    needGap B (density B v n i) n (errorAt B v n m a t i) a)

theorem prime_all {B : ℕ} (hB : Valid B) (v n : ℕ) :
    ∃ P : ℕ, ∀ {p : ℕ} [Fact (Nat.Prime p)], P ≤ p → All p B v n := by
  choose R hR using fun i : Fin 3 => prime hB (density B v n i) n
  refine ⟨Finset.univ.sup R,?_⟩
  intro p _ hp i
  exact hR i ((le_sup (f:=R) (mem_univ i)).trans hp)

#print axioms prime_all
end Rate
end Packet
end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
