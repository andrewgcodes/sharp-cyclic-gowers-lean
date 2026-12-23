import OrdersDefs

noncomputable section
namespace Cyclic.Orders
open Finset Sharp
open scoped Classical BigOperators
set_option autoImplicit false

variable {Ω B C : Type} [Fintype Ω] [Fintype B] [Fintype C]
variable {μ ν : Law Ω}

lemma sublaw.map (h : sublaw μ ν) (f : Ω → B) : sublaw (μ.map f) (ν.map f) := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := (μ.map_support f y).mp hy
  exact ν.mass_map_pos f (h x hx)

lemma sublaw_unif [Nonempty Ω] (μ : Law Ω) : sublaw μ (Law.unif Ω) :=
  fun x _ => Law.unif_positive x

lemma sublaw.post (h : sublaw μ ν) (f : Ω → B) {y : B} (hy : 0 < (μ.map f).mass y) :
    sublaw (μ.post f y) (ν.post f y) := by
  intro x hx
  obtain ⟨he,hx'⟩ := μ.post_support f hy hx
  have hp := h.map f _ hy
  rw [ν.post_mass f y hp,if_pos he]
  exact div_pos (h x hx') hp

lemma divAt_nonneg (h : sublaw μ ν) (f : Ω → B) : 0 ≤ divAt μ ν f :=
  (μ.map f).KL_nonneg _ (h.map f)

/-- Chain rule including fibres not charged by the first law. -/
theorem KL_chain (h : sublaw μ ν) (f : Ω → B) :
    μ.KL ν = divAt μ ν f + (μ.map f).avg (fun y => (μ.post f y).KL (ν.post f y)) := by
  simp only [divAt,Law.KL,Law.H,← Law.avg_sub]
  rw [μ.avg_post f (fun y x => -Real.log ((ν.post f y).mass x) - -Real.log ((μ.post f y).mass x)),
    Law.avg_map,← Law.avg_add]
  apply Law.avg_congr
  intro x hx
  have hy := μ.mass_map_pos f hx
  have hz := ν.mass_map_pos f (h x hx)
  rw [μ.post_mass f _ hy,ν.post_mass f _ hz,if_pos rfl,if_pos rfl,
    Real.log_div hx.ne' hy.ne',Real.log_div (h x hx).ne' hz.ne']
  ring

theorem divAt_le (h : sublaw μ ν) (f : Ω → B) : divAt μ ν f ≤ μ.KL ν := by
  rw [KL_chain h f]
  exact le_add_of_nonneg_right ((μ.map f).le_avg fun y hy =>
    (μ.post f y).KL_nonneg _ (h.post f hy))

theorem divAt_mono (h : sublaw μ ν) {f : Ω → B} {g : Ω → C}
    (hd : ∀ x y, f x = f y → g x = g y) : divAt μ ν g ≤ divAt μ ν f := by
  let _ := μ.type_nonempty
  let u := fun y => g (Function.invFun f y)
  have he (x) : u (f x) = g x := hd _ _ (Function.invFun_eq ⟨x,rfl⟩)
  simpa only [divAt,Law.map_map,he] using divAt_le (h.map f) u

theorem supported_unif [Nonempty Ω] {E : Ω → Prop} {n : ℕ} (he : eps n ≤ Cube.pr E) :
    ∃ ρ : Law Ω, Supported ρ E ∧ ρ.KL (Law.unif Ω) ≤ (n:ℝ) := by
  have hp : 0 < eps n := by unfold eps; positivity
  have h : 0 < (Law.unif Ω).probability E := hp.trans_le he
  refine ⟨(Law.unif Ω).given E,fun _ hx => ((Law.unif Ω).given_support E h hx).1,?_⟩
  rw [Law.given_KL _ _ h]
  apply (neg_le_neg (Real.log_le_log hp he)).trans
  rw [eps,one_div,Real.log_inv,neg_neg,Real.log_pow]
  exact mul_le_of_le_one_right (by positivity)
    ((Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)).trans (by norm_num))

#print axioms divAt_mono
#print axioms KL_chain
#print axioms supported_unif

end Cyclic.Orders
end
