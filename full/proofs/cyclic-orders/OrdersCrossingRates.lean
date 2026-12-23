import OrdersCrossingSensitivity

/-! For every fixed number of pivots the loss exponent
and log sensitivity are linear. Only the logarithm of
the threshold on the ambient order is quadratic. -/
noncomputable section
namespace Cyclic.Orders.Joint.Crossing
open Finset Gowers
open Arity (clockDiff)
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
open Sharp (eps)
variable {p M J : ℕ}
variable {A n m : ℕ}
open Arity


def rate : ℕ → ℕ → ℕ → ℕ
  | 0, M, _ => M+1
  | k+1, M, A => rate k (144*M+58) (A+A) + (64*M+32+2*A)

lemma rate_pos (k M A : ℕ) : 1 ≤ rate k M A := by
  cases k <;> rw [rate] <;> omega

lemma scale_pow {a b n : ℕ} (h : a ≤ b) :
    (2:ℕ)^(a*n) ≤ 2^(b*n) :=
  Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right n h)

set_option maxHeartbeats 800000 in
theorem total_scale (k : ℕ) (hn : 1 ≤ n) (hm : m ≤ M*n) (hj : J ≤ A*n^2) :
    finalCost k m ≤ rate k M A*n ∧ totalFactor k m J ≤ 2^(rate k M A*n) ∧
      requiredSize k m J ≤ 2^(rate k M A*n^2) := by
  induction k generalizing M A m J with
  | zero =>
    rw [finalCost,totalFactor,requiredSize,rate]
    exact ⟨hm.trans (Nat.mul_le_mul_right n (Nat.le_succ M)),
      Nat.one_le_pow _ _ (by decide),Nat.one_le_pow _ _ (by decide)⟩
  | succ k ih =>
    obtain ⟨h₁,h₂,h₃⟩ := ih (signed_scale hn hm) (list_scale hj)
    rw [finalCost,totalFactor,requiredSize,rate]
    refine ⟨h₁.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)),?_,?_⟩
    · refine (Nat.mul_le_mul h₂ (factor_scale hn hm hj)).trans ?_
      rw [← pow_add,← add_mul]
      exact scale_pow (by omega)
    · exact max_le ((sample_scale hn hm hj).trans (scale_pow (Nat.le_add_left _ _)))
        (h₃.trans (scale_pow (Nat.le_add_right _ _)))

#print axioms rate_pos
#print axioms scale_pow
#print axioms total_scale

end Cyclic.Orders.Joint.Crossing
end
