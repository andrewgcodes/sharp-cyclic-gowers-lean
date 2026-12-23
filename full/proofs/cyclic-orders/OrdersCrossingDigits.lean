import OrdersCrossingRadixBox

/-! Every public sample axis uses at most a linear number
of signed digits of n bits. The rank bound is independent of
the input signal, harmonic and numerical choices. -/
noncomputable section
namespace Cyclic.Orders.Joint.Crossing
open Finset Gowers
open Arity (clockDiff)
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
open Sharp (eps)
variable {p r m J : ℕ}
open Cyclic.Orders.Flag (X avg)
variable [Fact (Nat.Prime p)] {f : ZMod p → ℂ}
open Arity
open Cyclic.Orders.Flag (Word)
variable {d n : ℕ} {F : ZMod p → ℝ} {E : X p (d+1) → Prop} {ξ : X p (d+1) → ZMod p}
open NearFour (blockIndex)
variable {A C e : ℕ} {I : Type} {V : I → X p (d+1) → ZMod p → ℂ}
variable {s : History p} {U : Fin e → ZMod p} {j : ℕ}


def axisCost (d A : ℕ) := publicRate d A + (3*(d+1)+1)
def digitRank (d A : ℕ) := (9*d+11)*(axisCost d A+1)

lemma axis_length (d A : ℕ) (hn : 1 ≤ n) :
    arrayBits d A n ≤ n*(axisCost d A*n) := by
  have hu := Nat.le_mul_of_pos_right (3*(d+1)+1) (Nat.one_le_pow 2 n hn)
  rw [arrayBits,axisCost,mul_left_comm n,← sq,add_mul]
  omega

lemma axis_rank (A : ℕ) (hn : 1 ≤ n) (he : e ≤ 9*d+11) :
    e*(axisCost d A*n+1) ≤ digitRank d A*n := by
  rw [digitRank,mul_assoc,add_mul (axisCost d A) 1 n,one_mul]
  exact Nat.mul_le_mul he (add_le_add le_rfl hn)

theorem ArrayBound.of_digits (hn : 1 ≤ n) {x y : ZMod p} {ρ R : ℝ}
    (h : ArrayBound V j (expandBox n (axisCost d A*n) U) n x y ρ R) :
    ArrayBound V j U (arrayBits d A n) x y ρ R := by
  intro v w t t' hv ht
  exact h v w t t' (expand_lines hv (axis_length d A hn))
    (expand_along ht (axis_length d A hn))

#print axioms axis_length
#print axioms axis_rank
#print axioms ArrayBound.of_digits

end Cyclic.Orders.Joint.Crossing
end
