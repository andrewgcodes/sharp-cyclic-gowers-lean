import OrdersRemoveSequence

/-! A single choice of the base and cutoff covers all
three passes. The six affine thresholds are already included
in the common prime hypothesis. -/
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

structure Available (p d R B v n m a t c : ℕ) [NeZero p] (L : ℝ) : Prop where
  width : d ≤ n
  rank : d*R ≤ 2^v
  base : stack B v n ≤ t
  enough : 7*t ≤ c
  cut : cutoff B v n ≤ c
  gap : 2^sys B v n m a t ≤ L
  prime : All p B v n

theorem Available.at_axis (z : Available p d R₀ B₀ v₀ n₀ m₀ a₀ T₀ c₀ L) (i : Fin 3) :
    let x := density B₀ v₀ n₀ i
    Schedule p d R₀ n₀ (2^T₀) (2^c₀) x (prev₁ x n₀) (prev₂ x n₀)
      (one B₀ x n₀) (two B₀ x n₀) (errorAt B₀ v₀ n₀ m₀ a₀ T₀ i) a₀ L := by
  intro x
  have hk : needK B₀ x n₀ ≤ T₀ := (le_sup
    (f:=fun j : Fin 3 => needK B₀ (density B₀ v₀ n₀ j) n₀) (mem_univ i)).trans z.base
  have hc : needC x n₀ ≤ c₀ := (le_sup
    (f:=fun j : Fin 3 => needC (density B₀ v₀ n₀ j) n₀) (mem_univ i)).trans z.cut
  have hs : needGap B₀ x n₀ (errorAt B₀ v₀ n₀ m₀ a₀ T₀ i) a₀ ≤ sys B₀ v₀ n₀ m₀ a₀ T₀ :=
    le_sup (f:=fun j : Fin 3 => needGap B₀ (density B₀ v₀ n₀ j) n₀
      (errorAt B₀ v₀ n₀ m₀ a₀ T₀ j) a₀) (mem_univ i)
  exact schedule z.width (z.rank.trans (Nat.pow_le_pow_right (by decide)
    (density_le B₀ v₀ n₀ i))) hk z.enough hc
    ((pow_le_pow_right₀ (by norm_num) hs).trans z.gap) (z.prime i)

#print axioms Available.at_axis
end Rate
end Packet
end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
