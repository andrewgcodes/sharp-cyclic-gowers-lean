import OrdersPlaneEligible

/-! A C1 presentation preserving the true completion fibres.
The cutoff can be enlarged after the domain, list, and scale
budgets are fixed. -/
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

def Indexed (o : Fin 6) (S : Point (ZMod p) → Prop)
    (T : Joint.Chart.Data u (2^N) C Q.visible.X) (e a j : ℕ) :=
  let V := (Q.coefficients o).list
  ∃ q₀ : ℕ, 1 ≤ q₀ ∧ q₀ ≤ 2^e ∧
  ∃ E₁ : ZMod p × ZMod p → Prop,
    (∀ x y, E₁ (x,y) → Joint.Plane.has S (v+1) x y) ∧ eps a ≤ pr E₁ ∧
    ∃ (r' s' : ℕ) (g : Coeff Q.visible.dim → Coeff Q.visible.dim → Fin Z.board.count → ℝ),
    ∃ M : Menu.Plane p r' s' V.d j E₁
      (fun a b => q₀ • (Y.clocks.tasks o).q a b - g (T.coarse a) (T.coarse b)),
      M.U = V.U

def Ready (s m₁ m₂ : ℕ) :=
  ∀ {C : ℕ}, (2^lowBits N u s m₁ m₂)^7 ≤ C →
  ∀ T : Joint.Chart.Data u (2^N) C Q.visible.X,
  ∀ o, ∀ S : Point (ZMod p) → Prop, (∀ z, S z → Y.domain o z) → eps v ≤ pr S →
    Q.Indexed o S T (denBits N u s m₁ m₂ + (12305*P+12305*N)+2*H)
      (keepBits N u s m₁ m₂) (entryBits P N H u s m₁ m₂ l₀)

set_option maxHeartbeats 3000000 in
theorem ready
    (hr : r ≤ 2^u) (hs : 2*(12307*N+4*u)+3 ≤ s)
    (hL : gapBits P N H u s m₁ m₂ ≤ l₀)
    (h₁ : AffineAt (cost₁ N u s+1) m₁ p)
    (h₂ : AffineAt (remaining (cost₁ N u s) m₁+1) m₂ p) :
    Q.Ready s m₁ m₂ := by
  intro C hC T o S hS hp
  obtain ⟨ha,hb⟩ := cutoff hC
  have hL' : (2:ℝ)^(2000000*s+error P N H+100) ≤ 2^l₀ :=
    pow_le_pow_right₀ (by norm_num) (by unfold gapBits at hL;omega)
  have hd := (Q.coefficients o).list.rank.trans hr
  refine Q.identity o S hS hp hs hL' ha hb T (Q.eligible o hr hs hL hC h₁ h₂)
    (entry_bound hd ?_) ?_ ?_
  all_goals unfold entryBits;omega

#print axioms ready
end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
