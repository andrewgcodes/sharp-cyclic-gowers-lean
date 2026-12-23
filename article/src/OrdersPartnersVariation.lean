import OrdersPartnersKL

noncomputable section
namespace Cyclic.Orders
open Finset Sharp
open scoped Classical BigOperators
set_option autoImplicit false

variable {Ω B C : Type} [Fintype Ω] [Fintype B] [Fintype C]
variable {μ ν : Law Ω}

namespace Variation

/-- A short step starting at ν and pointing away from μ. -/
def Back (μ ν ρ : Law Ω) (t : ℝ) : Prop :=
  ∀ x, ρ.mass x = ν.mass x - t * (μ.mass x - ν.mass x)

variable {ρ : Law Ω} {t : ℝ}

lemma Back.avg (h : Back μ ν ρ t) (f : Ω → ℝ) :
    ρ.avg f = ν.avg f - t * (μ.avg f - ν.avg f) := by
  rw [Law.avg,Law.avg,Law.avg,← sum_sub_distrib,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by rw [h i]; ring

lemma Back.map (h : Back μ ν ρ t) (f : Ω → B) : Back (μ.map f) (ν.map f) (ρ.map f) t := by
  intro y
  simpa only [Law.avg_ite] using h.avg (fun x => if f x = y then 1 else 0)

lemma Back.sublaw (h : Back μ ν ρ t) (hs : Orders.sublaw μ ν) : Orders.sublaw ρ ν := by
  intro x hx
  by_contra! hn
  have he := le_antisymm hn (ν.nn x)
  have hm := le_antisymm (le_of_not_gt fun hμ => hn.not_gt (hs x hμ)) (μ.nn x)
  simp only [h x,he,hm,sub_self,mul_zero,lt_self_iff_false] at hx

lemma Back.KL (h : Back μ ν ρ t) (q : Law Ω) :
    ρ.KL q - ν.KL q = ρ.KL ν - t * (μ.KL q - ν.KL q - μ.KL ν) := by
  unfold Law.KL Law.H
  simp only [h.avg]
  ring

lemma coordinate {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a → 0 < b) :
    a * (-Real.log b) - a * (-Real.log a) ≤ a - b + (a-b)^2/b := by
  rcases hb.eq_or_lt with h|h
  · have h0 : a = 0 := le_antisymm (le_of_not_gt fun hp => h.not_lt (hab hp)) ha
    simp [h0,← h]
  rcases ha.eq_or_lt with ha'|ha'
  · rw [← ha']
    field_simp
    linarith
  calc
    _ = a * Real.log (a/b) := by rw [Real.log_div ha'.ne' h.ne']; ring
    _ ≤ a * (a/b-1) := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos ha' h)) ha
    _ = _ := by field_simp; ring

def chi (μ ν : Law Ω) : ℝ := ∑ x, (μ.mass x - ν.mass x)^2 / ν.mass x

lemma chi_nonneg (μ ν : Law Ω) : 0 ≤ chi μ ν :=
  sum_nonneg fun x _ => div_nonneg (sq_nonneg _) (ν.nn x)

lemma KL_le_chi (h : Orders.sublaw μ ν) : μ.KL ν ≤ chi μ ν := by
  have he := sum_le_sum (s := univ) fun x _ => coordinate (μ.nn x) (ν.nn x) (h x)
  rw [sum_sub_distrib,sum_add_distrib,sum_sub_distrib,μ.total,ν.total,sub_self,zero_add] at he
  exact he

lemma Back.quadratic (h : Back μ ν ρ t) (hs : Orders.sublaw μ ν) :
    ρ.KL ν ≤ t^2 * chi μ ν := by
  apply (KL_le_chi (h.sublaw hs)).trans_eq
  rw [chi,chi,mul_sum]
  apply sum_congr rfl
  intro x _
  rw [h x]
  ring

/-- A support inclusion makes the backward perturbation feasible.
The permitted step can depend on the actual masses. -/
lemma step (hs : Orders.sublaw μ ν) {δ : ℝ} (hd : 0 < δ) :
    ∃ (ρ : Law Ω) (t : ℝ), 0 < t ∧ t ≤ δ ∧ Back μ ν ρ t := by
  let R := ∑ x, μ.mass x / ν.mass x
  have hn (x : Ω) : 0 ≤ μ.mass x / ν.mass x := div_nonneg (μ.nn x) (ν.nn x)
  have hr : 0 ≤ R := sum_nonneg fun x _ => hn x
  let s := min δ (1/(R+1))
  have hp : 0 < s := lt_min hd (by positivity)
  have hsr : s * (R+1) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hbound (x) : μ.mass x ≤ R * ν.mass x := by
    rcases (μ.nn x).eq_or_lt with h|h
    · rw [← h]
      exact mul_nonneg hr (ν.nn x)
    exact (div_le_iff₀ (hs x h)).mp (single_le_sum (f := fun y => μ.mass y / ν.mass y)
      (fun y _ => hn y) (mem_univ x))
  let f := fun x => ν.mass x - s * (μ.mass x - ν.mass x)
  have hf (x) : 0 ≤ f x := by
    have hm := mul_le_mul_of_nonneg_left (hbound x) hp.le
    have hn' := mul_le_mul_of_nonneg_right hsr (ν.nn x)
    unfold f
    linarith only [hm,hn',mul_nonneg hp.le (ν.nn x)]
  have ht : ∑ x, f x = 1 := by
    unfold f
    rw [sum_sub_distrib,← mul_sum,sum_sub_distrib,ν.total,μ.total,sub_self,mul_zero,sub_zero]
  exact ⟨⟨f,hf,ht⟩,s,hp,min_le_left _ _,fun _ => rfl⟩

#print axioms Back.KL
#print axioms Back.quadratic
#print axioms step
end Variation

end Cyclic.Orders
end
