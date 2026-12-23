import OrdersArrayLiftSampleDistance

/-! Round all ordinary coefficients on their existing
support. Integer evaluation of the rounded polynomial is
exact, and the residual has uniformly small coefficients. -/
noncomputable section
namespace Cyclic.Orders.Joint.ArrayLift
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {d k m n i j A : ℕ} {w : Fin d → ℕ}
open Nil (Vec Model Cross)
open MvPolynomial
open Finsupp (degree)
variable {P : MvPolynomial (Fin m) ℝ}


def rounded (P : MvPolynomial (Fin m) ℝ) :=
  ∑ a ∈ P.support, monomial a ((round (coeff a P):ℤ) : ℝ)

lemma rounded_coeff (P : MvPolynomial (Fin m) ℝ) (a : Exponent m) :
    coeff a (rounded P) = ((round (coeff a P):ℤ) : ℝ) := by
  rw [rounded,coeff_sum]
  simp only [coeff_monomial]
  by_cases ha : a ∈ P.support
  · rw [sum_ite_eq',if_pos ha]
  have hz : coeff a P = 0 := not_ne_iff.mp (mt mem_support_iff.mpr ha)
  rw [sum_ite_eq',if_neg ha,hz]
  simp

lemma rounded_small (P : MvPolynomial (Fin m) ℝ) (a : Exponent m) :
    |coeff a (P - rounded P)| ≤ 1/2 := by
  rw [coeff_sub,rounded_coeff]
  exact abs_sub_round _

lemma rounded_degree (P : MvPolynomial (Fin m) ℝ) :
    (rounded P).totalDegree ≤ P.totalDegree := by
  rw [totalDegree]
  refine Finset.sup_le fun a ha => le_totalDegree ?_
  by_contra hn
  have hz := not_ne_iff.mp (mt mem_support_iff.mpr hn)
  exact mem_support_iff.mp ha (by simp [rounded_coeff,hz])

lemma rounded_integral {z : Sample m} (hz : Nil.integral z) (P : MvPolynomial (Fin m) ℝ) :
    Whole (eval z (rounded P)) := by
  choose t ht using hz
  rw [rounded,map_sum]
  refine Whole.sum _ fun a => ?_
  rw [eval_monomial]
  refine Whole.mul ⟨_,rfl⟩ ?_
  refine ⟨a.prod (fun i k => (t i)^k),?_⟩
  simp only [Finsupp.prod,Int.cast_prod,Int.cast_pow,ht]

#print axioms rounded_coeff
#print axioms rounded_small
#print axioms rounded_degree
#print axioms rounded_integral

end Cyclic.Orders.Joint.ArrayLift
end
