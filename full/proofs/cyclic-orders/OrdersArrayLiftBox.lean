import OrdersArrayLiftSupportCount

/-! A bound for the left correction at every sample in
the box. Its size depends on the number of sample axes,
the box radius and the step, with no factor for the sites. -/
noncomputable section
namespace Cyclic.Orders.Joint.ArrayLift
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {d k m n i j A : ℕ} {w : Fin d → ℕ}
open Nil (Vec Model Cross)
open MvPolynomial
open Finsupp (degree)
variable {P : MvPolynomial (Fin m) ℝ} {K : ℝ} {z : Sample m}


def boxCost (m k : ℕ) (K : ℝ) : ℝ := (((k+1)*(m+k)^k : ℕ) : ℝ) * K^k

lemma boxCost_nonneg (m k : ℕ) (hk : 1 ≤ K) : 0 ≤ boxCost m k K := by
  unfold boxCost
  positivity

lemma term_bound (hp : P.totalDegree ≤ k) (hP : ∀ t, |coeff t P| ≤ 1/2)
    (hk : 1 ≤ K) (hz : ∀ a, |z a| ≤ K) (t : Exponent m) (ht : t ∈ P.support) :
    |coeff t P * ∏ a ∈ t.support, z a ^ t a| ≤ K^k := by
  have hd : degree t ≤ k := (le_totalDegree ht).trans hp
  rw [abs_mul,Finset.abs_prod]
  refine (mul_le_of_le_one_left (by positivity) ((hP t).trans (by norm_num))).trans ?_
  refine le_trans ?_ (pow_le_pow_right₀ hk hd)
  rw [Finsupp.degree_apply,← Finset.prod_pow_eq_pow_sum]
  refine prod_le_prod (fun _ _ => abs_nonneg _) fun a _ => ?_
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hz a) _

theorem Small.bound {f : Sample m → ℝ} {l : ℕ} (hf : Small l f) (hl : l ≤ k)
    (hk : 1 ≤ K) (hz : ∀ a, |z a| ≤ K) : |f z| ≤ boxCost m k K := by
  obtain ⟨Q,hQ,hc,he⟩ := hf
  have hd := hQ.trans hl
  rw [← he z,eval_eq]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (term_bound hd hc hk hz)).trans ?_)
  rw [sum_const,nsmul_eq_mul,boxCost]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast support_card hd) (by positivity)

#print axioms boxCost_nonneg
#print axioms term_bound
#print axioms Small.bound

end Cyclic.Orders.Joint.ArrayLift
end
