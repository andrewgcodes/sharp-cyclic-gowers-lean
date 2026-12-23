import OrdersDescentNearMoments
import GowersOrthogonality

/-! A degree-k Boolean polynomial has a fixed positive proportion of
values large compared with any specified vertex, independently of d. -/
noncomputable section
namespace Cyclic.Orders.Near
open Finset Bonami
open scoped Classical BigOperators
set_option autoImplicit false

namespace Bonami
variable {k d : ℕ} {f : Word d → ℝ}

theorem paley (hf : low (k+1) f) :
    1/(4*9^k:ℝ) ≤ Cube.pr (fun u => second f ≤ 2 * f u ^ 2) := by
  let P := fun u => second f ≤ 2 * f u ^ 2
  have hp : 1 ≤ (9:ℝ)^k := one_le_pow₀ (by norm_num)
  rcases (second_nn f).eq_or_lt with hz | hpos
  · rw [Gowers.pr_expect]
    have hall (u) : second f ≤ 2 * f u ^ 2 := hz.symm.le.trans (by positivity)
    simp only [if_pos (hall _),Fintype.expect_const]
    exact div_le_one_of_le₀ (by linarith) (by positivity)
  let a (u : Word d) := if P u then (1:ℝ) else 0
  have ha : (𝔼 u, a u ^ 2) = Cube.pr P := by
    rw [Gowers.pr_expect]
    refine expect_congr rfl fun u _ => ?_
    unfold a
    split <;> norm_num
  have hl : second f / 2 ≤ 𝔼 u, a u * f u ^ 2 := by
    have h (u) : f u ^ 2 ≤ a u * f u ^ 2 + second f / 2 := by
      by_cases hu : P u
      · simp only [a,if_pos hu,one_mul]
        linarith only [hpos]
      · simp only [a,if_neg hu,zero_mul]
        unfold P at hu
        linarith only [hu]
    have hh := expect_le_expect (s := univ) (fun u _ => h u)
    rw [expect_add_distrib,Fintype.expect_const] at hh
    change second f ≤ (𝔼 u, a u * f u ^ 2) + second f / 2 at hh
    linarith only [hh]
  have hc : (𝔼 u, a u * f u ^ 2)^2 ≤ Cube.pr P * fourth f := by
    have hr : (𝔼 u, (f u ^ 2)^2) = fourth f := expect_congr rfl (fun _ _ => by ring)
    rw [← ha, ← hr]
    exact expect_mul_sq_le_sq_mul_sq univ a (fun u => f u ^ 2)
  have he := (pow_le_pow_left₀ (by positivity) hl 2).trans
    (hc.trans (mul_le_mul_of_nonneg_left (fourth_bound k d hf) (Cube.pr_range P).1))
  change 1/(4*9^k:ℝ) ≤ Cube.pr P
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hpos)
  linarith only [he]

end Bonami

theorem wide (k d : ℕ) : Wide k d := by
  intro f hf w
  refine (paley hf).trans (Cube.pr_mono ?_)
  intro u hu
  calc
    f w ^ 2 ≤ ((d:ℝ)+1)^k * second f := eval_bound k d hf w
    _ ≤ ((d:ℝ)+1)^k * (2 * f u ^ 2) := mul_le_mul_of_nonneg_left hu (by positivity)
    _ = 2*((d:ℝ)+1)^k * f u ^ 2 := by ring

#print axioms Bonami.paley
#print axioms wide
end Cyclic.Orders.Near
end
