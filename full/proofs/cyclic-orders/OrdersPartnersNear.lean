import OrdersPartnersNearBinary

noncomputable section
namespace Cyclic.Orders.Near
open Finset Sharp
open scoped Classical BigOperators
set_option autoImplicit false

variable {k d : ℕ} {Ω H : Type} [Fintype Ω] [Fintype H]
variable {ν : Law Ω} {X : Word d → Ω → H} {Z : Word d → H → ℝ}

lemma Wide.above (hw : Wide k d) {f : Word d → ℝ} (hf : low (k+1) f) {B u : ℝ}
    (hb : 0 < B) (hB : 2*((d:ℝ)+1)^k ≤ B^2) (hh : ∃ w, u < |f w|) :
    1/(4*9^k:ℝ) ≤ Cube.pr (fun w => u/B < |f w|) := by
  obtain ⟨w,hw'⟩ := hh
  apply (hw f hf w).trans
  apply Cube.pr_mono
  intro i hi
  have hx : (f w)^2 ≤ B^2 * (f i)^2 := hi.trans (mul_le_mul_of_nonneg_right hB (sq_nonneg _))
  rw [div_lt_iff₀ hb]
  apply hw'.trans_le
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,sq_abs,mul_comm]
  exact hx

lemma compare_log {q r t b : ℝ} (hq : 0 < q) (hr : 0 < r)
    (h : q*(t*(1/r)) ≤ 2*b + q*Real.log 2) :
    t ≤ 2*r/q*b + r*Real.log 2 := by
  field_simp at h ⊢
  linarith

variable {B u : ℝ}

theorem step_log (h : Star ν X) (hw : Wide k d)
    (hl : ∀ x, 0 < ν.mass x → low (k+1) (fun w => Z w (X w x)))
    (hb : 0 < B) (hB : 2*((d:ℝ)+1)^k ≤ B^2) (hu : 0 ≤ u) (hp : 0 < tail ν X Z u) :
    0 < tail ν X Z (u/B) ∧ -Real.log (tail ν X Z (u/B)) ≤
      (2*(4*9^k:ℝ)/((d:ℝ)+1)) * (-Real.log (tail ν X Z u)) + 4*9^k * Real.log 2 := by
  let E := fun x => ∃ w, u < |Z w (X w x)|
  let P := fun w y => u/B < |Z w y|
  let μ := ν.given E
  have hs : sublaw μ ν := fun _ hx => (ν.given_support E hp hx).2
  have hκ : 1/(4*9^k:ℝ) ≤ 𝔼 w, μ.probability (fun x => P w (X w x)) := by
    rw [avg_probability]
    apply μ.le_avg
    intro x hx
    exact hw.above (hl x (hs x hx)) hb hB (ν.given_support E hp hx).1
  have hdown : 0 < tail ν X Z (u/B) := by
    have hB' : 1 ≤ B := by
      apply le_of_sq_le_sq _ hb.le
      have hh : 1 ≤ ((d:ℝ)+1)^k := one_le_pow₀ (by simp)
      linarith
    refine hp.trans_le (ν.probability_mono ?_)
    rintro x ⟨w,hx⟩
    exact ⟨w,lt_of_le_of_lt (div_le_self hu hB') hx⟩
  refine ⟨hdown,?_⟩
  have hnn : 0 ≤ -Real.log (tail ν X Z (u/B)) :=
    neg_nonneg.mpr (Real.log_nonpos hdown.le (ν.probability_le_one _))
  have he (w : Word d) :
      ν.probability (fun x => P w (X w x)) ≤ Real.exp (- -Real.log (tail ν X Z (u/B))) := by
    rw [neg_neg,Real.exp_log hdown]
    exact ν.probability_mono (fun _ h => ⟨w,h⟩)
  have ht := star_events h hs P he
  have hc : μ.KL ν = -Real.log (tail ν X Z u) := ν.given_KL E hp
  rw [hc] at ht
  apply compare_log (by positivity) (by positivity)
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hκ hnn) (by positivity)).trans ht

theorem step (h : Star ν X) (hw : Wide k d)
    (hl : ∀ x, 0 < ν.mass x → low (k+1) (fun w => Z w (X w x)))
    (hb : 0 < B) (hB : 2*((d:ℝ)+1)^k ≤ B^2) (hu : 0 ≤ u) (hp : 0 < tail ν X Z u) :
    0 < tail ν X Z (u/B) ∧ -Real.log (tail ν X Z (u/B)) ≤
      (2*(4*9^k:ℝ)/((d:ℝ)+1)) * (-Real.log (tail ν X Z u)) + 4*9^k := by
  obtain ⟨h₁,h₂⟩ := step_log h hw hl hb hB hu hp
  have ht : Real.log 2 ≤ 1 :=
    (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)).trans (by norm_num)
  exact ⟨h₁,h₂.trans (add_le_add le_rfl (mul_le_of_le_one_right (by positivity) ht))⟩

#print axioms step_log
#print axioms step

end Cyclic.Orders.Near
end
