import OrdersNetworkNearFourPower

/-! A finite relative entropy estimate, with natural logarithms. -/

noncomputable section
namespace Cyclic.Orders.NearFour
open Finset Denom.Exact
open scoped Classical BigOperators
set_option autoImplicit false
variable {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I]

private lemma root_kl {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : 0 < x → 0 < y) :
    (Real.sqrt x - Real.sqrt y)^2 + (x-y) ≤ x * -Real.log y - x * -Real.log x := by
  obtain rfl|hx := hx.eq_or_lt
  · simp [Real.sq_sqrt hy]
  have hy' := h hx
  have hs := Real.log_le_sub_one_of_pos
    (Real.sqrt_pos.mpr (div_pos hy' hx))
  rw [Real.log_sqrt (by positivity),Real.log_div hy'.ne' hx.ne',Real.sqrt_div hy] at hs
  have hh := mul_le_mul_of_nonneg_left hs hx.le
  have he : x * (Real.sqrt y / Real.sqrt x) = Real.sqrt x * Real.sqrt y := by
    rw [← mul_div_assoc,div_eq_iff (by positivity)]
    nlinarith [congrArg (· * Real.sqrt y) (Real.sq_sqrt hx.le)]
  rw [mul_sub,he] at hh
  nlinarith only [hh,Real.sq_sqrt hx.le,Real.sq_sqrt hy]

theorem pinsker {α : Type} [Fintype α] {P Q : Law α} (h : sublaw P Q) :
    (∑ x, |P.mass x - Q.mass x|)^2 ≤ 4 * P.KL Q := by
  let f := fun x => |Real.sqrt (P.mass x) - Real.sqrt (Q.mass x)|
  let g := fun x => Real.sqrt (P.mass x) + Real.sqrt (Q.mass x)
  have hfg (x) : |P.mass x - Q.mass x| = f x * g x := by
    unfold f g
    rw [← abs_of_nonneg (show 0 ≤ Real.sqrt (P.mass x) + Real.sqrt (Q.mass x) by positivity),
      ← abs_mul,mul_comm (_-_) (_+_),← sq_sub_sq,Real.sq_sqrt (P.nn x),Real.sq_sqrt (Q.nn x)]
  have hf := sum_le_sum (s:=univ) (fun x _ => root_kl (P.nn x) (Q.nn x) (h x))
  rw [sum_add_distrib,sum_sub_distrib,P.total,Q.total,sub_self,add_zero,sum_sub_distrib] at hf
  have hf' : (∑ x, f x ^ 2) ≤ P.KL Q := by simpa only [f,sq_abs,Law.KL,Law.H,Law.avg] using hf
  have hg : (∑ x, g x ^ 2) ≤ 4 := by
    calc _ ≤ ∑ x, 2 * (P.mass x + Q.mass x) := by
            apply sum_le_sum
            intro x _
            unfold g
            nlinarith only [Real.sq_sqrt (P.nn x),Real.sq_sqrt (Q.nn x),
              sq_nonneg (Real.sqrt (P.mass x) - Real.sqrt (Q.mass x))]
         _ = 4 := by rw [← mul_sum,sum_add_distrib,P.total,Q.total];norm_num
  simp_rw [hfg]
  rw [mul_comm 4]
  exact (sum_mul_sq_le_sq_mul_sq univ f g).trans
    (mul_le_mul hf' hg (by positivity) (P.KL_nonneg Q h))

#print axioms pinsker

end Cyclic.Orders.NearFour
end
