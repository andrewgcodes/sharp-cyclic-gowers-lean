import OrdersPlaneBounds

/-! Quantitative hypotheses for the two-variable identity
depend on the chosen rank bound and on the scalar exponents.
They do not depend on the values of the response table. -/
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

variable (Q : Y.Plan u v P N r ((2:ℝ)^l₀))

lemma rank_ok (hr : r ≤ 2^u) (o : Fin 6) (N' s : ℕ) :
    Q.visible.dim * (Q.coefficients o).list.d ≤ 2^(48*(cost₁ N' u s+1)) := by
  apply (Nat.mul_le_mul (Q.visible.lifts.size.trans Nat.lt_two_pow_self.le)
    ((Q.coefficients o).list.rank.trans hr)).trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold cost₁ paired;omega)

set_option maxHeartbeats 1200000 in
theorem eligible (o : Fin 6)
    (hr : r ≤ 2^u) (hs : 2*(12307*N+4*u)+3 ≤ s)
    (hL : gapBits P N H u s m₁ m₂ ≤ l₀)
    (hC : (2^lowBits N u s m₁ m₂)^7 ≤ C)
    (h₁ : AffineAt (cost₁ N u s+1) m₁ p)
    (h₂ : AffineAt (remaining (cost₁ N u s) m₁+1) m₂ p) :
    Budget p Q.visible.dim (Q.coefficients o).list.d u C (error P N H)
      (cost₁ N u s) (94*s) (pairCost s) (pairError s (error P N H))
      m₁ m₂ (denBits N u s m₁ m₂) (radiusBits P N H u s m₁ m₂) ((2:ℝ)^l₀) := by
  refine Joint.Scale.budget (by omega) ?_ ?_ (Q.rank_ok hr o N s) h₁ h₂
  · exact (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide)
      (Nat.le_add_left _ N)) 7).trans hC
  apply pow_le_pow_right₀ (by norm_num)
  exact le_trans (Nat.le_add_left _ _) hL

lemma cutoff {N u s m₁ m₂ C : ℕ} (hC : (2^lowBits N u s m₁ m₂)^7 ≤ C) :
    (2^N)^7 ≤ C ∧ (Joint.Chart.Data.laterBase s)^7 ≤ C := by
  constructor
  · exact (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide)
      (Nat.le_add_right N _)) 7).trans hC
  exact (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide)
    (show 94*s ≤ lowBits N u s m₁ m₂ by unfold lowBits cutoffBits;omega)) 7).trans hC

#print axioms eligible
end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
