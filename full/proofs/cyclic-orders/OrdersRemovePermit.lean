import OrdersRemoveCosts

/-! Choose the scaled tests once the allowed base and gap
have been fixed. The cutoff length enters only through the
separate inequality on its seventh power. -/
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

theorem permit {v n m a b t c R : ℕ} (hd : d ≤ n)
    (hk : 12*(v+1+1)+1 ≤ t) (hn : n+10 ≤ t) (hc : 7*t ≤ c)
    (hL : 2^(48*(v+1+1)+testBits m a+7) ≤ L)
    (hA : AffineAt (v+1+1) b p) (hr : d*R ≤ 2^v) :
    Permit p d R n (2^t) (2^c) v b (testBits m a) L := by
  have h₀ : 2^(12*(v+1+1)) < 2^t := Nat.pow_lt_pow_right (by decide) (by omega)
  have h₁ : (2^t)^7 ≤ (2:ℕ)^c := by
    rw [← pow_mul,mul_comm t]
    exact Nat.pow_le_pow_right (by decide) hc
  exact ⟨Nat.le_self_pow (by omega) _,h₁,Catalogue.large hd hn,h₀,
    Nat.pow_le_pow_right (by decide) (by omega),hL,hA,
    hr.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩

lemma first_grows (v n : ℕ) : v ≤ firstMeasure v n := by
  unfold firstMeasure priorLevel otherMass Preserve.loss
  omega

lemma second_grows (v n B : ℕ) : v ≤ mass₁ (firstMeasure v n) (one B v n) := by
  have h := first_grows v n
  unfold mass₁
  omega

lemma grows (v n B : ℕ) : v ≤ nextMass B v n := by
  have h := second_grows v n B
  change v ≤ mass₁ (mass₁ (firstMeasure v n) (one B v n)) _
  unfold mass₁ at *
  omega

#print axioms permit
#print axioms grows
end Rate
end Packet
end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
