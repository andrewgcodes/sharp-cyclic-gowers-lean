import OrdersCornerWordWrite

/-! Both lists used in the integer fourth difference
have logarithmic width at most t for sufficiently large t. -/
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


theorem word_width (b m W C R : ℕ) :
    ∃ n : ℕ, ∀ t ≥ n, 2 ≤ t →
      2*(R*t^(2*b+2)) ≤ 2^t ∧
      (1+m*t^b+m*t^b)*(3*((W+2*C+7)*(C*t^(b+1)))) ≤ 2^t := by
  obtain ⟨n,hn⟩ := Filter.eventually_atTop.1
    (NearFour.Extract.eventually_small (2*R) (2*b+2))
  obtain ⟨n',hn'⟩ := Filter.eventually_atTop.1
    (NearFour.Extract.eventually_small ((1+m+m)*(3*((W+2*C+7)*C))) (2*b+1))
  refine ⟨max n n',?_⟩
  intro t ht ht'
  constructor
  · rw [← mul_assoc]
    exact hn t (le_of_max_le_left ht)
  have hh : 1 ≤ t^b := Nat.one_le_pow _ _ (by omega)
  have hb : 1+m*t^b+m*t^b ≤ (1+m+m)*t^b := by
    rw [add_mul,add_mul,one_mul]
    omega
  apply (Nat.mul_le_mul_right _ hb).trans
  apply le_trans _ (hn' t (le_of_max_le_right ht))
  rw [show 2*b+1=b+(b+1) by omega,pow_add]
  exact le_of_eq (by ring)

#print axioms word_width
end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
