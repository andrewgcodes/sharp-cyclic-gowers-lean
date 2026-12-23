import OrdersCrossingScale

/-! A quadratic bit budget suffices for all calls while
the logarithm of the sensitivity remains linear in the
input scale. -/
noncomputable section
namespace Cyclic.Orders.Joint.Crossing
open Finset Gowers
open Arity (clockDiff)
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
open Sharp (eps)
variable {p M J : ℕ}
variable {A n m : ℕ}


lemma weight_scale (hn : 1 ≤ n) (hm : m ≤ M*n) (hj : J ≤ A*n^2) :
    powerSize (16*m+5) (J+J) ≤ 2^((16*M+2*A+9)*n) := by
  unfold powerSize
  refine (Nat.mul_le_mul_left _ (doubled_bits hn hj)).trans ?_
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  simp only [add_mul,mul_assoc]
  omega

theorem factor_scale (hn : 1 ≤ n) (hm : m ≤ M*n) (hj : J ≤ A*n^2) :
    stepFactor m J ≤ 2^((16*M+2*A+15)*n) := by
  have hw := weight_scale hn hm hj
  have hp : 1 ≤ 2^((16*M+2*A+9)*n) := Nat.one_le_pow _ _ (by decide)
  calc
    _ ≤ 2^6 * 2^((16*M+2*A+9)*n) := by unfold stepFactor; omega
    _ ≤ _ := by
      rw [← pow_add]
      apply Nat.pow_le_pow_right (by decide : 0 < 2)
      rw [show 16*M+2*A+15=16*M+2*A+9+6 by omega,add_mul (16*M+2*A+9) 6 n]
      omega

#print axioms weight_scale
#print axioms factor_scale

end Cyclic.Orders.Joint.Crossing
end
