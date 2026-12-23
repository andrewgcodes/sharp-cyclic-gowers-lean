import OrdersPlaneFifth

/-! The same coefficient lists and projections support a range
of density thresholds. Each application uses its own smaller
multiplier budgets in the same chart. -/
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

set_option maxHeartbeats 2000000 in
def resize (hρ : probeCost K t b ≤ v')
    (h₁ : v'+1+2*u+10 ≤ P') (h₂ : 12307*P'+2*u+10 ≤ N')
    (h₃ : 27*N'+4 ≤ Z.board.b) (h₄ : 90*N' ≤ k)
    (h₅ : 3025*N'+8*H+7 ≤ l₀) :
    Y.Plan u v' P' N' r ((2:ℝ)^l₀) where
  visible := Q.visible
  coefficients := Q.coefficients
  W := Q.W
  gap := Q.gap
  density o := (eps_le hρ).trans (Y.domain_density o)
  chart := by
    intro C hC
    exact Joint.Chart.chart (Nat.le_self_pow (by omega) _) hC
      (Nat.pow_le_pow_right (by decide) (by omega)) Q.visible.lifts
  fits := by
    intro C hC T o
    exact Y.two_sides o (Q.coefficients o).list (Q.coefficients o).enc.encode _ (Q.gap o)
      T hC Q.visible.lifts Q.visible.stable Q.visible.visible h₁ h₂ h₃ h₄
      (pow_le_pow_right₀ (by norm_num) h₅)

structure Stage (H u : ℕ) where
  v : ℕ
  P : ℕ
  N : ℕ
  s : ℕ
  b₁ : ℕ
  b₂ : ℕ
  first : v+1+2*u+10 ≤ P
  second : 12307*P+2*u+10 ≤ N
  third : 2*(12307*N+4*u)+3 ≤ s

namespace Stage
variable (M : Stage H u)

def output := keepBits M.N u M.s M.b₁ M.b₂ + (M.v+1)
def cut := lowBits M.N u M.s M.b₁ M.b₂
def bits := gapBits M.P M.N H u M.s M.b₁ M.b₂
def width (l₀ : ℕ) := entryBits M.P M.N H u M.s M.b₁ M.b₂ l₀
def scale := denBits M.N u M.s M.b₁ M.b₂ + (12305*M.P+12305*M.N)+2*H

lemma large : 1 ≤ M.N ∧ u ≤ M.N ∧ M.N ≤ M.cut := by
  have := M.first
  have := M.second
  unfold cut lowBits
  omega

lemma before : 3025*M.N+8*H+7 ≤ M.bits := by
  unfold bits gapBits
  omega

def LiftsAt (p : ℕ) [NeZero p] :=
  let i := cost₁ M.N u M.s
  AffineAt (i+1) M.b₁ p ∧ AffineAt (remaining i M.b₁+1) M.b₂ p

end Stage
end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
