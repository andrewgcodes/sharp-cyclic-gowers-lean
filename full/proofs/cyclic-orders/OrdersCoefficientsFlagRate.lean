import OrdersCoefficientsFlagDefs

/-! The concatenated list costs polynomially many generators in the
fixed-order parameter. Its logarithm fits the same precision budget. -/
noncomputable section
namespace Cyclic.Orders.Flag
open Finset Gowers NearFour.Exact
open Sharp (eps)
open scoped Classical BigOperators ComplexConjugate Pointwise
set_option autoImplicit false
variable {r A M d k t : ℕ}

namespace Shift

def rate (A M r : ℕ) := A + M*A + 2*r

def total (A M r : ℕ) := M + M*A^r + (25 + 7*2^r)*rate A M r

lemma size (hr : 2 ≤ r) (ht : 2 ≤ t) (hd : d ≤ A*t^(2*r)) (hk : k ≤ M*(A*t^2)) :
    d+k ≤ rate A M r * t^(2*r) ∧ d+k ≤ 2^(rate A M r * t^2) := by
  have h : d+k ≤ (A+M*A)*t^(2*r) := by
    rw [add_mul]
    refine Nat.add_le_add hd (hk.trans ?_)
    rw [← mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
  refine ⟨h.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)),h.trans ?_⟩
  have hp := Nat.mul_le_mul (Nat.lt_two_pow_self (n := A+M*A)).le
    (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := t)).le (2*r))
  rw [← pow_mul,← pow_add] at hp
  apply hp.trans
  apply Nat.pow_le_pow_right (by decide)
  rw [rate,add_mul,Nat.mul_comm t (2*r)]
  exact Nat.add_le_add (Nat.le_mul_of_pos_right _ (by positivity))
    (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) t))

lemma dominate (A M r : ℕ) : M ≤ total A M r ∧ M*A^r ≤ total A M r ∧
    25*rate A M r ≤ total A M r ∧ 7*2^r*rate A M r ≤ total A M r := by
  rw [total,add_mul]
  omega

#print axioms size
end Shift
end Cyclic.Orders.Flag
end
