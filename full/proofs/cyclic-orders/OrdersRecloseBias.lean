import OrdersRecloseSimultaneous

/-! Uniform short phases force large normalized
Fourier coefficients. Parseval then bounds the actual
mass of the simultaneous solutions, independently of the
modulus. -/
noncomputable section
namespace Cyclic.Orders.Joint.Reclose
open Finset Gowers
open NearFour.Exact (center center_circle center_unique chi_center_le)
open Sharp (eps)
open Cube (pr)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p n : ℕ} [NeZero p] {D : ZMod p → Prop} {S : Finset (ZMod p)}


def indicator (D : ZMod p → Prop) (x : ZMod p) : ℂ := if D x then 1 else 0

lemma large_hat {a : ZMod p} (h : ∀ x, D x → |center (a*x)| ≤ 1/32) :
    pr D / 2 ≤ ‖hat (indicator D) a‖ := by
  apply le_trans _ (Complex.re_le_norm _)
  rw [Gowers.pr_expect,div_eq_mul_one_div,expect_mul,hat,Complex.re_expect]
  refine expect_le_expect fun x _ => ?_
  by_cases hx : D x
  · have he := (Complex.abs_re_le_norm _).trans (chi_center_le a x)
    rw [Complex.sub_re,Complex.one_re] at he
    rw [if_pos hx,indicator,if_pos hx,one_mul,one_mul,Complex.conj_re]
    linarith only [(abs_le.mp he).1,h x hx]
  simp [hx,indicator]

lemma parseval_bound (h : ∀ a ∈ S, ∀ x, D x → |center (a*x)| ≤ 1/32) :
    (S.card:ℝ) * pr D ≤ 4 := by
  have hi : (∑ a, ‖hat (indicator D) a‖^2) = pr D := by
    rw [Gowers.parseval,Gowers.pr_expect]
    refine expect_congr rfl fun x _ => ?_
    by_cases hx : D x <;> simp [indicator,hx]
  have hs : (S.card:ℝ) * (pr D / 2)^2 ≤ pr D := by
    have hp : 0 ≤ pr D / 2 := div_nonneg (Cube.pr_range D).1 (by norm_num)
    calc
      _ = ∑ _a ∈ S, (pr D / 2)^2 := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ a ∈ S, ‖hat (indicator D) a‖^2 :=
        sum_le_sum fun a ha => pow_le_pow_left₀ hp (large_hat (h a ha)) 2
      _ ≤ ∑ a, ‖hat (indicator D) a‖^2 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
      _ = pr D := hi
  by_cases he : 0 < pr D
  · refine le_of_mul_le_mul_right ?_ he
    linarith only [hs]
  rw [le_antisymm (le_of_not_gt he) (Cube.pr_range _).1]
  norm_num

#print axioms large_hat
#print axioms parseval_bound

end Cyclic.Orders.Joint.Reclose
end
