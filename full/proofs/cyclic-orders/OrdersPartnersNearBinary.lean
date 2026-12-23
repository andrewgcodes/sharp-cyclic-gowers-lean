import OrdersPartnersNearDefs
import OrdersPartnersKL

noncomputable section
namespace Cyclic.Orders.Near
open Finset Sharp
open scoped Classical BigOperators
set_option autoImplicit false

variable {k d : ℕ} {Ω H : Type} [Fintype Ω] [Fintype H]
variable {ν : Law Ω} {X : Word d → Ω → H} {Z : Word d → H → ℝ}

lemma avg_uniform {K : Type} [Fintype K] [Nonempty K] (f : K → ℝ) :
    (Law.unif K).avg f = 𝔼 i, f i := by
  rw [Fintype.expect_eq_sum_div_card,Law.avg]
  simp only [Law.unif,← mul_sum,div_eq_inv_mul]

lemma avg_probability {μ : Law Ω} {E : Word d → Ω → Prop} :
    (𝔼 w, μ.probability (E w)) = μ.avg (fun x => Cube.pr (fun w => E w x)) := by
  rw [← avg_uniform]
  exact Law.avg_swap (Law.unif _) μ (fun w x => if E w x then 1 else 0)

/-- The binary entropy loss is at most log 2. This scaled Gibbs test
also works when the event is null under the reference measure. -/
theorem binary {μ : Law Ω} (h : sublaw μ ν) (A : Ω → Prop) {t : ℝ}
    (hA : ν.probability A ≤ Real.exp (-t)) :
    t * μ.probability A ≤ μ.KL ν + Real.log 2 := by
  let f := fun x => (if A x then Real.exp t else (1:ℝ))/2
  have hlog : μ.avg (fun x => Real.log (f x)) = t * μ.probability A - Real.log 2 := by
    rw [Law.probability,← Law.avg_smul,← μ.avg_const (Real.log 2),← Law.avg_sub]
    apply μ.avg_congr
    intro x _
    by_cases ha : A x
    · simp only [f,ha,if_true,mul_one,Real.log_div (Real.exp_pos t).ne' (by norm_num : (2:ℝ) ≠ 0),Real.log_exp]
    · simp only [f,ha,if_false,mul_zero,one_div,Real.log_inv,zero_sub]
  have hle : ν.avg f ≤ (1 + Real.exp t * ν.probability A) * (1/2) := by
    rw [Law.probability,← Law.avg_smul,← ν.avg_const 1,← ν.avg_add,← ν.avg_mul]
    apply ν.avg_mono
    intro x _
    by_cases ha : A x <;> simp only [f,ha,if_true,if_false,Law.avg_const,mul_one,mul_zero] <;> linarith
  have hmul := mul_le_mul_of_nonneg_left hA (Real.exp_pos t).le
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at hmul
  have hg := μ.gibbs ν h f (fun x => by unfold f; split <;> positivity)
  linarith

theorem binary_projection {μ : Law Ω} (h : sublaw μ ν) (f : Ω → H)
    (A : H → Prop) {t : ℝ} (hA : ν.probability (fun x => A (f x)) ≤ Real.exp (-t)) :
    t * μ.probability (fun x => A (f x)) ≤ divAt μ ν f + Real.log 2 := by
  have hn : (ν.map f).probability A ≤ Real.exp (-t) := by
    simpa only [Law.probability,Law.avg_map] using! hA
  simpa only [divAt,Law.probability,Law.avg_map] using! binary (h.map f) A hn

theorem star_events (h : Star ν X) {μ : Law Ω} (hs : sublaw μ ν)
    (E : Word d → H → Prop) {t : ℝ}
    (he : ∀ w, ν.probability (fun x => E w (X w x)) ≤ Real.exp (-t)) :
    ((d:ℝ)+1) * (t * (𝔼 w, μ.probability (fun x => E w (X w x)))) ≤
      2 * μ.KL ν + ((d:ℝ)+1) * Real.log 2 := by
  have hh : (𝔼 w, t * μ.probability (fun x => E w (X w x))) ≤
      𝔼 w, (divAt μ ν (X w) + Real.log 2) :=
    expect_le_expect fun w _ => binary_projection hs (X w) (E w) (he w)
  rw [← mul_expect,expect_add_distrib,Fintype.expect_const] at hh
  exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (d:ℝ)+1)).trans
    (by rw [mul_add]; exact add_le_add (h μ hs) le_rfl)

#print axioms binary_projection
#print axioms star_events

end Cyclic.Orders.Near
end
