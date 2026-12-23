import OrdersCrossingLengths

/-! The signed loss at one pivot is independent of the
size of the dictionary. The latter enters the large sample
length and the exponent used for normalized powers. -/
noncomputable section
namespace Cyclic.Orders.Joint.Crossing
open Finset Gowers
open Arity (clockDiff)
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
open Sharp (eps)
variable {p r m J : ℕ} [Fact (Nat.Prime p)]
variable {I : Type} [Fintype I] [Nonempty I]
open Cyclic.Orders.Flag (X avg)


def moveCost (m : ℕ) := 144*m+58

lemma dyadic_mul (a b : ℕ) : eps a * eps b = eps (a+b) := by
  unfold eps
  rw [pow_add,one_div,one_div,one_div,mul_inv]

lemma dyadic_half (a : ℕ) : eps a / 2 = eps (a+1) := by
  rw [← dyadic_mul,show eps 1 = 1/2 by norm_num [eps],← div_eq_mul_one_div]

lemma dyadic_probe (a : ℕ) : probeGain (eps a) = eps (1+(a*2+2)*2) := by
  have he : eps a ^ 2 / 4 = eps (a*2+2) := by
    rw [← eps_pow,← dyadic_mul,show eps 2 = 1/4 by norm_num [eps],← div_eq_mul_one_div]
  rw [probeGain,he,← eps_pow,← dyadic_mul,show eps 1 = 1/2 by norm_num [eps]]

lemma dyadic_filter (m : ℕ) :
    1/(32*(filterLength m:ℝ)) = eps (64*m+27+5) := by
  rw [eps,pow_add,filterLength,Nat.cast_pow,Nat.cast_ofNat,mul_comm (32:ℝ)]
  norm_num

theorem dyadic_gain (m : ℕ) :
    eps m ^ 16 / 2 * seedGain (filterLength m) (eps (16*m+5)) = eps (moveCost m) := by
  rw [seedGain,dyadic_filter,dyadic_probe,← eps_pow,dyadic_half,dyadic_mul,dyadic_mul]
  congr 1
  unfold moveCost
  omega

#print axioms dyadic_mul
#print axioms dyadic_half
#print axioms dyadic_probe
#print axioms dyadic_filter
#print axioms dyadic_gain

end Cyclic.Orders.Joint.Crossing
end
