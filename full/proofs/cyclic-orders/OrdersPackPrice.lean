import OrdersPackJoint
import OrdersCapacityPrice

/-! The signed relative growth has at most a constant times
t^(3b+2) bits. No estimate for the modulus is used here. -/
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

variable {q ℓ a : ℕ}

lemma dim_le :
    (∑ i, dim Q i) ≤ 3*r := by
  have h (i) : dim Q i ≤ r := (Q.roleList i).rank
  exact (sum_le_sum (s:=univ) (fun i _ => h i)).trans_eq (by
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul])

lemma bound {E : ℕ} (ht : 2 ≤ t)
    (ha : 2 ≤ E) (hr : 3*r ≤ E*t^(b+1))
    (h₁ : d ≤ E*t^b) (h₂ : m' ≤ E*t^b)
    (h₃ : q+a+2 ≤ E*t^b) (h₄ : ℓ ≤ E*t^b)
    (h₅ : k ≤ E*t^b) :
    growth Q k d m' q a ℓ ≤ (12*E^2*E)*t^(3*b+2) := by
  let A₀ := E*t^b
  let w := ∑ i, dim Q i
  have he : 2 ≤ A₀ := ha.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))
  have hw : w ≤ A₀*t := by
    unfold A₀
    rw [mul_assoc,← pow_succ]
    exact dim_le.trans hr
  have hR : k+Capacity.price (dim Q) a ≤ A₀*w+A₀^2 := by
    have hk := h₅.trans (Nat.le_self_pow (by decide : 2 ≠ 0) A₀)
    rw [Capacity.price]
    exact (Nat.add_le_add hk (Nat.mul_le_mul_right w
      (show a+2 ≤ A₀ by unfold A₀;omega))).trans_eq (add_comm _ _)
  apply le_trans (Capacity.tuple_bound he h₁ h₂
    (show q+a ≤ E*t^b by omega) h₄ hR hw)
  have hj : 11+t ≤ 12*t := by omega
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hj)).trans_eq
  unfold A₀
  rw [show 3*b+2=b+b+b+2 by omega,pow_add,pow_add,pow_add]
  ring

#print axioms bound
end Packet
end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
