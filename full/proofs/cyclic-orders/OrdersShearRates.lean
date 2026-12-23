import OrdersShearHigher

/-! Count powers of the original precision when the
number of variables in one slot grows as a fixed power.
Each missing slot removes one factor of this width. -/
noncomputable section
namespace Cyclic.Orders.Joint.Shear
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {k r i j n A : ℕ}
open ArrayLift (Layer profile)
open Nil (Vec)
variable {e l : ℕ}


def layerConstant (k A : ℕ) := k*A + 2^k*(A+1)^k

lemma faces_scaled (hn : 1 ≤ n) (hr : r ≤ A*n^e) (k i : ℕ) :
    2^k*(r+1)^(k-i) ≤ 2^k*(A+1)^k*n^(e*(k-i)) := by
  have hu : r+1 ≤ (A+1)*n^e := by
    rw [add_mul,one_mul]
    exact Nat.add_le_add hr (Nat.one_le_pow _ _ hn)
  refine (Nat.mul_le_mul_left (2^k) (Nat.pow_le_pow_left hu (k-i))).trans ?_
  rw [mul_pow,← pow_mul,← mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (Nat.succ_pos A) (Nat.sub_le k i)))

theorem level_scaled (hn : 1 ≤ n) (hr : r ≤ A*n^e) (hk : 2 ≤ k) (hi : 1 ≤ i) :
    Fintype.card (Layer (grade k r) i) ≤ layerConstant k A*n^(e*(k-i)) := by
  rw [layerConstant,add_mul]
  by_cases hi' : i = 1
  · subst i
    refine (first_card k r).trans (Nat.add_le_add ?_ (faces_scaled hn hr k 1))
    rw [mul_assoc k A]
    exact Nat.mul_le_mul_left k (hr.trans (Nat.mul_le_mul_left A
      (Nat.pow_le_pow_right hn (Nat.le_mul_of_pos_right _ (by omega)))))
  have ht := (high_card k r (by omega : 2 ≤ i)).trans (faces_bound k r i)
  exact (ht.trans (faces_scaled hn hr k i)).trans (Nat.le_add_left ..)

lemma exponent_drop (he : 1 ≤ e) (hl : 1+e*(k-1) ≤ l) (hi : 1 ≤ i) :
    e*(k-i) ≤ l-i := by
  by_cases hik : i ≤ k
  · have h := Nat.le_mul_of_pos_left (i-1) he
    rw [show k-1 = (k-i)+(i-1) by omega,mul_add] at hl
    omega
  rw [Nat.sub_eq_zero_of_le (by omega : k ≤ i),mul_zero]
  exact Nat.zero_le _

#print axioms faces_scaled
#print axioms level_scaled
#print axioms exponent_drop

end Cyclic.Orders.Joint.Shear
end
