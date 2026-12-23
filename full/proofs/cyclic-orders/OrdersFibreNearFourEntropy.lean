import OrdersFibreNearFourChannelDefs

/-! Entropy under approximate quadratic domination. Adding uniform
mass to the comparison law bounds the cost on the exceptional part
without a lower bound on the point probabilities. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open Finset
open Sharp (eps)
open scoped Classical BigOperators Pointwise ComplexConjugate
set_option autoImplicit false
namespace Channel
open Fourier
variable {G : Type} [Fintype G] [AddCommGroup G]
  {S : Finset (Fourier.Char G)} {n m : ℕ}


def floored (Q : Law G) : Law G where
  mass x := (Q.mass x + 1/(Fintype.card G:ℝ))/2
  nn x := by have := Q.nn x; positivity
  total := by
    have hd : 0 < (Fintype.card G:ℝ) := by positivity
    rw [← sum_div,sum_add_distrib,Q.total,sum_const,card_univ,nsmul_eq_mul,
      mul_one_div,div_self hd.ne']
    norm_num

lemma robust_entropy (P Q : Law G) {B : ℝ} (hB : 1 ≤ B)
    (r : G → ℝ) (hr : ∀ x, 0 ≤ r x)
    (hc : ∀ x, P.mass x ≤ B * Q.mass x ^ 2 + r x) :
    P.H ≤ Real.log (8*B) + 4*(∑ x, r x)*Real.log (2*Fintype.card G) := by
  let D := (Fintype.card G:ℝ)
  have hD : 1 ≤ D := by unfold D; exact_mod_cast (show 1 ≤ Fintype.card G from Fintype.card_pos)
  have hp : 0 < D := zero_lt_one.trans_le hD
  have hlow (x : G) : 1/(2*D) ≤ (floored Q).mass x := by
    change 1/(2*D) ≤ (Q.mass x + 1/D)/2
    rw [mul_comm 2,div_mul_eq_div_div]
    linarith only [Q.nn x]
  have hpos (x) : 0 < (floored Q).mass x := (by positivity : 0 < 1/(2*D)).trans_le (hlow x)
  have hlog : 0 ≤ Real.log (2*D) := Real.log_nonneg (by linarith)
  have hbig : 0 < 8*B := by linarith
  have hb : 0 ≤ Real.log (8*B) := Real.log_nonneg (by linarith)
  have hu (x : G) : P.mass x * (2 * -Real.log ((floored Q).mass x)) ≤
      P.mass x * (Real.log (8*B) + -Real.log (P.mass x)) + 4*r x * Real.log (2*D) := by
    rcases (P.nn x).eq_or_lt with hz|hx
    · rw [← hz,zero_mul,zero_mul,zero_add]
      exact mul_nonneg (mul_nonneg (by norm_num) (hr x)) hlog
    by_cases h : P.mass x ≤ 2*B*Q.mass x^2
    · have hq : Q.mass x ≤ 2*(floored Q).mass x := by
        change Q.mass x ≤ 2*((Q.mass x + 1/D)/2)
        linarith [show 0 < 1/D by positivity]
      have hh : P.mass x ≤ 8*B*((floored Q).mass x)^2 := by
        refine h.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Q.nn x) hq 2)
          (by linarith : 0 ≤ 2*B)).trans_eq ?_)
        ring
      have hl := Real.log_le_log hx hh
      rw [Real.log_mul hbig.ne' (pow_ne_zero _ (hpos x).ne'),Real.log_pow] at hl
      norm_num at hl
      exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (by linarith) hx.le)
        (mul_nonneg (mul_nonneg (by norm_num) (hr x)) hlog)
    · have he : P.mass x ≤ 2*r x := by linarith only [hc x,h]
      have hl := Real.log_le_log (by positivity : 0 < 1/(2*D)) (hlow x)
      rw [one_div,Real.log_inv] at hl
      have hneg := Real.log_nonpos hx.le (P.le_one x)
      apply le_add_of_nonneg_of_le (mul_nonneg hx.le (by linarith only [hb,hneg]))
      calc
        _ ≤ P.mass x * (2 * Real.log (2*D)) :=
          mul_le_mul_of_nonneg_left (by linarith only [hl]) hx.le
        _ ≤ 2*r x * (2 * Real.log (2*D)) :=
          mul_le_mul_of_nonneg_right he (by positivity)
        _ = _ := by ring
  have ht : P.avg (fun x => 2 * -Real.log ((floored Q).mass x)) ≤
      P.avg (fun x => Real.log (8*B) + -Real.log (P.mass x)) + 4*(∑ x, r x)*Real.log (2*D) := by
    unfold Law.avg
    rw [mul_sum,sum_mul,← sum_add_distrib]
    exact sum_le_sum fun x _ => hu x
  rw [Law.avg_smul,Law.avg_add,Law.avg_const] at ht
  have h := P.H_le_cross (floored Q) (fun x _ => hpos x)
  change P.H ≤ Real.log (8*B) + 4*(∑ x, r x)*Real.log (2*D)
  unfold Law.H at *
  linarith only [h,ht]

#print axioms robust_entropy
end Channel
end Cyclic.Orders.NearFour
end
