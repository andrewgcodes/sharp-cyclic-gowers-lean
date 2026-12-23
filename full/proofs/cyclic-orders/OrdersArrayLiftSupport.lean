import OrdersArrayLiftCommutator

/-! A coordinate lies in level i exactly when all of
its nonzero sample coefficients leave at least i units
of weight. This includes the zero polynomial. -/
noncomputable section
namespace Cyclic.Orders.Joint.ArrayLift
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {d k m n i j A : ℕ} {w : Fin d → ℕ}
open Nil (Vec Model Cross)
open MvPolynomial
open Finsupp (degree)


theorem depth_iff (P : MvPolynomial (Fin m) ℝ) :
    Depth i k (fun y => eval y P) ↔
      ∀ t : Exponent m, k < i + degree t → coeff t P = 0 := by
  constructor
  · rintro ⟨Q,hQ,he⟩
    have h : Q = P := MvPolynomial.funext he
    subst Q
    intro t ht
    rcases hQ with rfl|hd
    · simp
    apply coeff_eq_zero_of_totalDegree_lt
    change P.totalDegree < degree t
    omega
  intro h
  refine ⟨P,?_,fun _ => rfl⟩
  by_cases hi : i ≤ k
  · right
    have hu : P.totalDegree ≤ k-i := by
      rw [totalDegree]
      refine Finset.sup_le fun t ht => ?_
      change degree t ≤ k-i
      by_contra! hh
      exact mem_support_iff.mp ht (h t (by omega))
    omega
  left
  apply MvPolynomial.ext
  intro t
  rw [h t (by omega),coeff_zero]

def weight (u : Coeff w m 1) := w u.val.1 - degree u.val.2

lemma weight_positive (u : Coeff w m 1) : 1 ≤ weight u := by
  have h := u.property
  unfold weight
  omega

lemma weight_le (u : Coeff w m 1) : weight u ≤ w u.val.1 := Nat.sub_le _ _

lemma weight_balance (u : Coeff w m 1) :
    weight u + degree u.val.2 = w u.val.1 := by
  have h := u.property
  unfold weight
  omega

#print axioms depth_iff
#print axioms weight_positive
#print axioms weight_le
#print axioms weight_balance

end Cyclic.Orders.Joint.ArrayLift
end
