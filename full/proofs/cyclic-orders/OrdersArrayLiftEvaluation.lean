import OrdersArrayLiftHeight

/-! A single axis at an integral sample has integral
multiplier. On a box of radius K the same multiplier
has magnitude at most K to the original step. -/
noncomputable section
namespace Cyclic.Orders.Joint.ArrayLift
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {d k n i j A : ℕ} {w : Fin d → ℕ}
open Nil (Vec Model Cross)
open MvPolynomial
variable (G : Model d) (m : ℕ)
open Nil (axis axis_self)
open Finsupp (degree)


lemma factor_integer {z : Sample m} (hz : Nil.integral z) (i : Fin (dim G m)) :
    ∃ t : ℤ, factor G m i z = (t:ℝ) := by
  choose y hy using hz
  refine ⟨(powers G m i).prod (fun a l => (y a)^l),?_⟩
  unfold factor Finsupp.prod
  simp only [Int.cast_prod,Int.cast_pow,hy]

lemma powers_degree (i : Fin (dim G m)) : degree (powers G m i) ≤ G.step := by
  have he : 1 + degree (powers G m i) ≤ G.w (letter G m i) := (order G m i).property
  exact le_trans (by omega) (G.degree (letter G m i))

theorem factor_bound {z : Sample m} {K : ℝ} (hK : 1 ≤ K)
    (hz : ∀ a, |z a| ≤ K) (i : Fin (dim G m)) : |factor G m i z| ≤ K^G.step := by
  rw [factor,Finsupp.prod,Finset.abs_prod]
  refine le_trans ?_ (pow_le_pow_right₀ hK (powers_degree G m i))
  rw [Finsupp.degree_apply,← Finset.prod_pow_eq_pow_sum]
  refine prod_le_prod (fun _ _ => abs_nonneg _) fun a _ => ?_
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hz a) _

theorem project_axis_integral (h : Closed G m) {z : Sample m} (hz : Nil.integral z)
    (i : Fin (dim G m)) (t : ℤ) : Nil.integral (projectAt G m h z (axis i t)) := by
  obtain ⟨a,ha⟩ := factor_integer G m hz i
  rw [project_axis,ha,← Int.cast_mul]
  exact Nil.axis_int _ _

#print axioms factor_integer
#print axioms powers_degree
#print axioms factor_bound
#print axioms project_axis_integral

end Cyclic.Orders.Joint.ArrayLift
end
