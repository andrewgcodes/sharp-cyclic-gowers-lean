import OrdersCoordExpPoly
import Mathlib.LinearAlgebra.Lagrange

/-! Degree-bounded line estimates. Interpolating at k+1 fixed points
of the unit interval bounds the sum of the absolute coefficients.
This constant is independent of all ambient dimensions. -/
noncomputable section
namespace Cyclic.Orders.Nil.LineBound
open Finset
set_option autoImplicit false
variable {k d : ℕ} {A R : ℝ}

private def node (k i : ℕ) : ℝ := (i:ℝ)/((k:ℝ)+1)

private def weight (k j : ℕ) : ℝ :=
  ∑ i ∈ range (k+1), |(Lagrange.basis (range (k+1)) (node k) i).coeff j|

def cost (k : ℕ) : ℝ := 1 + ∑ j ∈ range (k+1), weight k j

lemma cost_one (k : ℕ) : 1 ≤ cost k := by
  unfold cost weight
  exact le_add_of_nonneg_right (by positivity)

lemma coeff_sum (p : Polynomial ℝ) (hp : p.natDegree ≤ k)
    (hA : 0 ≤ A) (h : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → |p.eval t| ≤ A) :
    ∑ j ∈ range (k+1), |p.coeff j| ≤ cost k * A := by
  have hi : Function.Injective (node k) := by
    intro i j he
    exact Nat.cast_injective (R := ℝ) ((div_left_inj' (by positivity : (k:ℝ)+1 ≠ 0)).mp he)
  have hd : p.degree < ((range (k+1)).card : WithBot ℕ) := by
    apply lt_of_le_of_lt Polynomial.degree_le_natDegree
    rw [card_range]
    exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hp)
  have he := Lagrange.eq_interpolate (v := node k) hi.injOn hd
  unfold cost
  rw [add_mul,one_mul,Finset.sum_mul]
  refine le_trans ?_ (le_add_of_nonneg_left hA)
  apply sum_le_sum
  intro j _
  conv_lhs => rw [he,Lagrange.interpolate_apply,Polynomial.finsetSum_coeff]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [weight,Finset.sum_mul]
  apply sum_le_sum
  intro i hi'
  have hn : node k i ≤ 1 := (div_le_one (by positivity : (0:ℝ) < (k:ℝ)+1)).mpr
    (by exact_mod_cast (mem_range.mp hi').le)
  rw [Polynomial.coeff_C_mul,abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (h _ (by unfold node; positivity) hn) (abs_nonneg _)

theorem growth {f : ℝ → ℝ} (hf : realCurve.deg k f)
    (hA : 0 ≤ A) (h : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → |f t| ≤ A) (hr : 1 ≤ R) :
    |f R| ≤ cost k * A * R^k := by
  obtain ⟨p,hp,he⟩ := hf
  have ha := coeff_sum p hp hA (fun t ht ht' => by rw [← he]; exact h t ht ht')
  rw [he,Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp)]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right ha (pow_nonneg (zero_le_one.trans hr) k)))
  rw [Finset.sum_mul]
  apply sum_le_sum
  intro i hi
  rw [abs_mul,abs_pow,abs_of_nonneg (zero_le_one.trans hr)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (Nat.le_of_lt_succ (mem_range.mp hi)))
    (abs_nonneg _)

theorem change {f : ℝ → ℝ} (hf : realCurve.deg k f)
    (hA : 0 ≤ A) (h : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → |f t| ≤ A) {u : ℝ}
    (hu : 0 ≤ u) (hu' : u ≤ 1) : |f u - f 0| ≤ cost k * A * u := by
  obtain ⟨p,hp,he⟩ := hf
  have ha := coeff_sum p hp hA (fun t ht ht' => by rw [← he]; exact h t ht ht')
  simp only [he,Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp),← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right ha hu))
  rw [Finset.sum_mul]
  apply sum_le_sum
  intro i _
  rw [← mul_sub,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  cases i with
  | zero => simpa using hu
  | succ i =>
    rw [zero_pow (Nat.succ_ne_zero _),sub_zero,abs_pow,abs_of_nonneg hu,pow_succ]
    exact mul_le_of_le_one_left hu (pow_le_one₀ hu hu')

#print axioms growth
#print axioms change
end Cyclic.Orders.Nil.LineBound
end
