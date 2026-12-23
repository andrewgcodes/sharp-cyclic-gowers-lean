import OrdersTensorReclose

/-! At the original power scale, reclosure
preserves the exponent of the upper rank. The logarithm of
this rank and the graph correction both have the original
linear bit budget. -/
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


def layerPrice (L : ℕ) := L + 3*(1+3*L)*L + 3*L*(2*L+4*L+10)

lemma layer_price (L t b : ℕ) (ht : 2 ≤ t) :
    fullLength (L*t^b) (L*t^(b+1)) (L*t^(2*b+2)) ≤ layerPrice L*t^(2*b+2) := by
  let z := t^(b+1)
  have he : 1 ≤ z := Nat.one_le_pow _ _ (by omega)
  have hn : L*t^b ≤ L*z := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
  have hs : t^(2*b+2) = z*z := by unfold z;rw [← pow_add];congr 1;omega
  have hu : 1 + 3*(L*t^b) ≤ (1+3*L)*z := by rw [add_mul,one_mul,mul_assoc];omega
  have hv : probes (L*t^b) (L*z) ≤ (2*L+4*L+10)*z := by
    unfold probes
    rw [add_mul,add_mul,mul_assoc 2,mul_assoc 4]
    omega
  rw [fullLength,layerPrice,add_mul,add_mul]
  apply Nat.add_le_add
  · apply Nat.add_le_add le_rfl
    rw [hs,show 3*(1+3*L)*L*(z*z) = 3*((1+3*L)*z)*(L*z) by ring]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hu)
  rw [hs,show 3*L*(2*L+4*L+10)*(z*z) = 3*(L*z)*((2*L+4*L+10)*z) by ring]
  exact Nat.mul_le_mul_left _ hv

lemma layer_log {t b : ℕ} (hb : 3 ≤ b) (ht : 2 ≤ t) (P : ℕ) :
    P*t^(2*b+2) ≤ 2^((P+(2*b+2))*t^b) := by
  have h₀ : 1 ≤ t^b := Nat.one_le_pow _ _ (by omega)
  have h₁ : t ≤ t^b := Nat.le_self_pow (by omega) _
  rw [add_mul,pow_add 2,mul_comm (2*b+2),pow_mul 2 (t^b) (2*b+2)]
  exact Nat.mul_le_mul ((Nat.lt_two_pow_self (n:=P)).le.trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ h₀)))
    (Nat.pow_le_pow_left (h₁.trans Nat.lt_two_pow_self.le) _)

lemma reclose_cost {t b : ℕ} (hb : 3 ≤ b) (ht : 2 ≤ t) (P C L : ℕ) :
    finalBits (L*t^b) (P*t^b) C t ≤ (C+2*L+2*P+12)*t^b := by
  have h₀ : 1 ≤ t^b := Nat.one_le_pow _ _ (by omega)
  have he := Nat.mul_le_mul_left C (Nat.pow_le_pow_right (by omega : 0 < t) (by omega : 2 ≤ b))
  unfold finalBits
  rw [add_mul,add_mul,add_mul,mul_assoc 2 L,mul_assoc 2 P]
  omega

#print axioms layer_price
#print axioms layer_log
#print axioms reclose_cost

end Cyclic.Orders.Joint.Response
end
