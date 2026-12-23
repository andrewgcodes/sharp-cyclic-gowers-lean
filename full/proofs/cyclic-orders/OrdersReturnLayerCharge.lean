import OrdersReturnLayerTransfer

/-! The top dimension may exceed a linear number
of coordinates. Only its logarithm is needed in the height
estimate. -/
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

open NearFour.Slope (Gap)
open Cyclic.Orders.Joint.Probe (Net allRelations tolerance allCorners)
open Cyclic.Orders.Joint.Response.Board.Chosen.Clocks (probeCost total bits)

open Cyclic.Orders.Joint.Response.Scale (room horizon)
open Gowers
open Gowers.Glue (unit)
open Return.Anchored (Plan)
open Return.Anchored.Plan (top)


def logCharge (b m R : ℕ) := m + 2*R + (2*b+2)

lemma log_charge {b t : ℕ} (hb : 3 ≤ b) (ht : 2 ≤ t) (m R : ℕ) :
    m*t^b ≤ 2^(logCharge b m R*t^b) ∧
    2*(R*t^(2*b+2)) ≤ 2^(logCharge b m R*t^b) := by
  have h₀ : 1 ≤ t^b := Nat.one_le_pow _ _ (by omega)
  have h₁ : t ≤ t^b := Nat.le_self_pow (by omega) _
  constructor
  · apply (Nat.lt_two_pow_self.le : m*t^b ≤ 2^(m*t^b)).trans
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by unfold logCharge;omega))
  rw [← mul_assoc]
  have h₂ : t^(2*b+2) ≤ 2^(t*(2*b+2)) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
  apply (Nat.mul_le_mul Nat.lt_two_pow_self.le h₂).trans
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  calc
    _ ≤ 2*R*t^b + t^b*(2*b+2) :=
      Nat.add_le_add (Nat.le_mul_of_pos_right _ h₀) (Nat.mul_le_mul_right _ h₁)
    _ ≤ _ := by unfold logCharge;rw [add_mul,add_mul,mul_comm (t^b)];omega

def bitCharge (b e m c v w s R T H : ℕ) :=
  1 + e + m + 3*(c*9+2) + 3*v + w + 2 + s + logCharge b m R + 20*T + v + H + 8

lemma bit_charge {b t : ℕ} (ht : 2 ≤ t) (e m c v w s R T H : ℕ) :
    let n := bitCharge b e m c v w s R T H
    1 ≤ n ∧
    e*t^b + m*t^b + 3*(c*t^b*9+2) + 3*(v*t^b) + w*t^b + 2*t^b + s*t^b ≤ n*t^b ∧
    3*(v*t^b)+logCharge b m R*t^b+20*(T*t^b)+v*t^b+w*t^b+H*t^b+8 ≤ n*t^b := by
  intro n
  have h₀ : 1 ≤ t^b := Nat.one_le_pow _ _ (by omega)
  unfold n bitCharge
  refine ⟨by omega,?_,?_⟩ <;> ring_nf <;> omega

#print axioms log_charge
#print axioms bit_charge

end Cyclic.Orders.Joint.Response
end
