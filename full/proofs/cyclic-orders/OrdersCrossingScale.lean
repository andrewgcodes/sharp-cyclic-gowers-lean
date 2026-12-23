import OrdersCrossingSelected

/-! Bound the updated loss and the logarithm of the
sampling length. The quadratic budget enters only in
the latter estimate. -/
noncomputable section
namespace Cyclic.Orders.Joint.Crossing
open Finset Gowers
open Arity (clockDiff)
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
open Sharp (eps)
variable {p M J : ℕ}
variable {A n m : ℕ}


lemma signed_scale (hn : 1 ≤ n) (hm : m ≤ M*n) :
    moveCost m ≤ (144*M+58)*n := by
  rw [moveCost,add_mul,mul_assoc]
  omega

lemma list_scale (hj : J ≤ A*n^2) : J+J ≤ (A+A)*n^2 := by
  rw [add_mul]
  exact add_le_add hj hj

lemma sample_scale (hn : 1 ≤ n) (hm : m ≤ M*n) (hj : J ≤ A*n^2) :
    sampleLength m (J+J) ≤ 2^((64*M+32+2*A)*n^2) := by
  have hs : n ≤ n^2 := by rw [sq]; exact Nat.le_mul_of_pos_right n hn
  have hu := hm.trans (Nat.mul_le_mul_left M hs)
  unfold sampleLength
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  rw [add_mul,add_mul,mul_assoc 64,mul_assoc 2]
  omega

lemma doubled_bits (hn : 1 ≤ n) (hj : J ≤ A*n^2) :
    J+J+1 ≤ 2^((2*A+3)*n) := by
  have h₁ : 1 ≤ n^2 := Nat.one_le_pow _ _ hn
  have h₂ : n ≤ 2^n := (Nat.lt_two_pow_self (n:=n)).le
  calc
    _ ≤ (2*A+1)*n^2 := by rw [add_mul,one_mul,mul_assoc]; omega
    _ ≤ 2^(2*A+1)*(2^n)^2 :=
      Nat.mul_le_mul (Nat.lt_two_pow_self (n:=2*A+1)).le (Nat.pow_le_pow_left h₂ _)
    _ ≤ _ := by
      rw [← pow_mul,← pow_add]
      apply Nat.pow_le_pow_right (by decide : 0 < 2)
      have hh := Nat.le_mul_of_pos_right (2*A+1) hn
      rw [show 2*A+3=2*A+1+2 by omega,add_mul]
      omega

#print axioms signed_scale
#print axioms list_scale
#print axioms sample_scale
#print axioms doubled_bits

end Cyclic.Orders.Joint.Crossing
end
