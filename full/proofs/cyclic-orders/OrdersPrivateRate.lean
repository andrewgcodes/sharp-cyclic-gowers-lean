import OrdersPrivateTriple

/-! For H ordinary bits and M hidden positions, each private
list has rank at most a constant times H M. The multiplier in the
constant depends on the seed length per hidden position. -/
noncomputable section
namespace Cyclic.Orders.Joint.Menu
open Finset
open Cube (pr)
open Sharp (eps)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false

open Denom.Exact (IBox)
open Cyclic.Orders.Joint.Dilation (Seed mult Covers)
namespace Plane

def factor (A B J : ℕ) :=
  (B+6)*((A+1+J)*(A+1)+((A+1)*(A+1)+(A+A)))

theorem width_bound (A B J H M : ℕ) (hH : 1 ≤ H) (hM : H ≤ M) :
    width B (A*H) (A*H) (A*M) (J*M) ≤ factor A B J * (H*M) := by
  have h₁ : A*H+1 ≤ (A+1)*H := by rw [add_mul,one_mul];omega
  have h₂ := h₁.trans (Nat.mul_le_mul_left _ hM)
  have h₃ : A*H+1+J*M ≤ (A+1+J)*M := by rw [add_mul (A+1) J];exact Nat.add_le_add h₂ le_rfl
  have h₄ := Nat.mul_le_mul_left (A*M) hH
  rw [mul_one] at h₄
  have h₅ := Nat.add_le_add (Nat.mul_le_mul h₃ h₁)
    (Nat.add_le_add (Nat.mul_le_mul h₁ h₂) (Nat.add_le_add h₄ h₄))
  exact (Nat.mul_le_mul_left (B+6) h₅).trans_eq (by unfold factor;ring)

theorem private_rate (A B J t b : ℕ) (ht : 2 ≤ t) (hb : 1 ≤ b) :
    18 * width B (A*t^b) (A*t^b) (A*t^(b+1)) (J*t^(b+1)) ≤
      (18 * factor A B J) * (t^b)^3 := by
  have h₁ : t ≤ t^b := by simpa using Nat.pow_le_pow_right (show 0 < t by omega) hb
  have h₂ : t^b ≤ t^(b+1) := Nat.pow_le_pow_right (by omega) (by omega)
  apply (Nat.mul_le_mul_left 18 (width_bound A B J _ _ (by omega) h₂)).trans
  rw [← mul_assoc]
  apply Nat.mul_le_mul_left
  rw [pow_succ t b,pow_succ (t^b) 2,pow_two,← mul_assoc]
  exact Nat.mul_le_mul_left _ h₁

#print axioms width_bound
#print axioms private_rate
end Plane
end Cyclic.Orders.Joint.Menu
end
