import OrdersNetworkQuantClock
import OrdersShortQuantRaw

noncomputable section
namespace Cyclic.Orders.Nil.Quant
open Finset Bin
open scoped Classical BigOperators Matrix
set_option autoImplicit false
variable {d : ℕ} (G : Model d)

lemma base_norm (x) : ‖base G x‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun _ => norm_le_pi_norm x _

lemma coeff_bound (x a) : |coeff G x a| ≤ ‖x‖ := by
  unfold coeff
  split
  · exact norm_le_pi_norm x _
  · simp

lemma join_sub {x y : Vec d} {s t : ℝ} : join s x - join t y = join (s-t) (x-y) := by
  funext i
  cases i using Fin.cases <;> simp only [Pi.sub_apply,join_zero,join_succ]

lemma clock_bound {M : ℝ} (hg : G.ChartBound M) (hm : 2 ≤ M) :
    (clock G).ChartBound M := by
  have hp := zero_le_one.trans hg.one
  refine ⟨hg.one,?_,?_⟩
  · intro R hR x y u v hx hy hu hv
    have hr := zero_le_one.trans hR
    have hl : M * R^G.step ≤ M * R^(clock G).step :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (Nat.le_succ _)) hp
    have ht : 2 ≤ M * R^(clock G).step :=
      hm.trans (le_mul_of_one_le_right hp (one_le_pow₀ hR))
    rw [clock_mul,clock_mul,join_sub]
    refine norm_join (by positivity) ?_ ?_
    · rw [add_sub_add_comm]
      apply (abs_add_le _ _).trans
      have h₁ : |x 0 - u 0| ≤ ‖x-u‖ := norm_le_pi_norm (x-u) 0
      have h₂ : |y 0 - v 0| ≤ ‖y-v‖ := norm_le_pi_norm (y-v) 0
      apply le_trans _ (mul_le_mul_of_nonneg_right ht (by positivity))
      rw [two_mul]
      exact add_le_add (h₁.trans (le_max_left _ _)) (h₂.trans (le_max_right _ _))
    · exact (hg.mul R hR _ _ _ _ ((norm_tail x).trans hx) ((norm_tail y).trans hy)
        ((norm_tail u).trans hu) ((norm_tail v).trans hv)).trans
        (mul_le_mul hl (max_le_max (norm_tail (x-u)) (norm_tail (y-v))) (by positivity)
        (by positivity))
  · intro R hR x y hx hy
    have hr := zero_le_one.trans hR
    rw [clock_inv,clock_inv,join_sub]
    refine norm_join (by positivity) ?_ ?_
    · rw [neg_sub_neg,abs_sub_comm]
      exact (show |x 0-y 0| ≤ ‖x-y‖ from norm_le_pi_norm (x-y) 0).trans
        (le_mul_of_one_le_left (norm_nonneg _) (one_le_mul_of_one_le_of_one_le
          hg.one (one_le_pow₀ hR)))
    · exact (hg.inv R hR _ _ ((norm_tail x).trans hx) ((norm_tail y).trans hy)).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (Nat.le_succ _)) hp)
          (norm_tail (x-y)) (norm_nonneg _) (by positivity))

def unitCost (M : ℝ) :=
  M + 1 + ((d:ℝ)+1)^G.step * (2*((d:ℝ)+1)*M)^(rawExp G.step)

lemma raw_unit {M : ℝ} (hG : G.ChartBound M) (x y : Vec (dim G))
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖(raw G).mul x y‖ ≤ unitCost G M := by
  have hp := zero_le_one.trans hG.one
  apply (pi_norm_le_iff_of_nonneg (by unfold unitCost; positivity)).mpr
  apply keys
  rintro (i|a)
  · change ‖base G (op G x y) i‖ ≤ _
    rw [base_op]
    apply (norm_le_pi_norm _ _).trans
    apply (hG.mul_bound 1 le_rfl _ _ ((base_norm G x).trans hx) ((base_norm G y).trans hy)).trans
    simp only [mul_one,one_pow,unitCost]
    exact le_trans (le_add_of_nonneg_right (by norm_num)) (le_add_of_nonneg_right (by positivity))
  · change |op G x y (key G (.inr a))| ≤ _
    rw [op,pack_right,Pi.add_apply,act_apply]
    apply (abs_add_le _ _).trans
    unfold unitCost
    refine add_le_add ((coeff_bound G x _).trans (hx.trans (le_add_of_nonneg_left hp))) ?_
    apply (abs_sum_le_sum_abs _ _).trans
    have he (b : Index G) : |rho G (base G x) a.val b * coeff G y b| ≤
        (2*((d:ℝ)+1)*M)^(rawExp G.step) := by
      rw [abs_mul]
      apply (mul_le_of_le_one_right (abs_nonneg _) ((coeff_bound G y b).trans hy)).trans
      simpa only [mul_one] using
        (rho_estimate hG (R:=1) le_rfl ((base_norm G x).trans hx) ((base_norm G x).trans hx)
          a.val b).1
    apply (sum_le_sum (s:=univ) (fun b _ => he b)).trans
    rw [sum_const,card_univ,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast index_card G) (by positivity)

#print axioms raw_unit
#print axioms clock_bound

end Cyclic.Orders.Nil.Quant
end
