import OrdersRemoveOutput

/-! The rank input to all six scaled metric passes is
polynomial in the original parameter. Its fixed coefficient
may depend on the later cutoff. -/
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

theorem threshold_rank (b e m R : ℕ) (hb : 1 ≤ b) :
    ∃ n : ℕ, ∀ t ≥ n, m*t^b*(2*(R*t^(2*b+2))) ≤ 2^(initialMass (e*t^b) (m*t^b)) := by
  obtain ⟨n,hn⟩ := Filter.eventually_atTop.1
    (NearFour.Extract.eventually_small (m*(2*R)) (3*b+2))
  refine ⟨n,?_⟩
  intro t ht
  by_cases h : m = 0
  · simp [h]
  have hv : t ≤ initialMass (e*t^b) (m*t^b) := by
    have hh : t ≤ m*t^b := (Nat.le_self_pow (Nat.ne_of_gt hb) _).trans
      (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero h))
    unfold initialMass
    omega
  have hh := (hn t ht).trans (Nat.pow_le_pow_right (by decide) hv)
  rw [show 3*b+2=b+(2*b+2) by omega,pow_add] at hh
  exact le_trans (le_of_eq (by ring)) hh

#print axioms threshold_rank
end Rate
end Packet
end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
