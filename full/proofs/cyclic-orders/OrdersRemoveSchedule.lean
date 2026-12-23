import OrdersRemovePermit

/-! One instance of the quantitative schedule, with the
two large-prime requirements exposed. -/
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
open Joint.Scale (AffineAt)
variable {R₀ B₀ T₀ c₀ a₀ v₀ n₀ m₀ : ℕ}

def Requests (p B v n : ℕ) [NeZero p] :=
  AffineAt (firstMeasure v n+1+1) (one B v n) p ∧
    AffineAt (mass₁ (firstMeasure v n) (one B v n)+1+1) (two B v n) p

theorem schedule (hd : d ≤ n₀) (hr : d*R₀ ≤ 2^v₀)
    (hk : needK B₀ v₀ n₀ ≤ T₀) (hc : 7*T₀ ≤ c₀) (hc' : needC v₀ n₀ ≤ c₀)
    (hL : 2^needGap B₀ v₀ n₀ m₀ a₀ ≤ L) (hA : Requests p B₀ v₀ n₀) :
    Schedule p d R₀ n₀ (2^T₀) (2^c₀) v₀ (prev₁ v₀ n₀) (prev₂ v₀ n₀)
      (one B₀ v₀ n₀) (two B₀ v₀ n₀) m₀ a₀ L := by
  unfold needK at hk
  unfold needC at hc'
  have h₁ := le_of_max_le_left hk
  have h₂ := le_of_max_le_left (le_of_max_le_right hk)
  have h₃ := le_of_max_le_right (le_of_max_le_right hk)
  have hs {k : ℕ} (h : k ≤ needGap B₀ v₀ n₀ m₀ a₀) : 2^k ≤ L :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h).trans hL
  have hh {t : ℕ} (h : 7*(94*t) ≤ c₀) : Joint.Chart.Data.laterBase t ^ 7 ≤ (2:ℕ)^c₀ := by
    rw [Joint.Chart.Data.laterBase,← pow_mul,mul_comm _ 7]
    exact Nat.pow_le_pow_right (by decide) h
  refine ⟨hh (le_of_max_le_left hc'),le_rfl,hh (le_of_max_le_right hc'),le_rfl,
    hs ((le_max_left _ _).trans (le_max_left _ _)),hs ((le_max_right _ _).trans (le_max_left _ _)),
    permit hd h₁ h₃ hc (hs ((le_max_left _ _).trans (le_max_right _ _))) hA.1 ?_,
    permit hd h₂ h₃ hc (hs ((le_max_right _ _).trans (le_max_right _ _))) hA.2 ?_⟩
  · exact hr.trans (Nat.pow_le_pow_right (by decide) (first_grows _ _))
  exact hr.trans (Nat.pow_le_pow_right (by decide) (second_grows _ _ _))

#print axioms schedule
end Rate
end Packet
end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
