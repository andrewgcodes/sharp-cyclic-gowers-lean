import OrdersDefs

/-!
# A second-moment witness for a finite probability law

All event bounds use the original finite law, including the requirement
that the witness carry positive mass.
-/
noncomputable section
namespace Cyclic.Orders.Geometric
open Finset
open scoped Classical
set_option autoImplicit false
variable {Ω ι : Type} [Fintype Ω] [Fintype ι] (ν : Law Ω)

lemma union_bound (P : ι → Ω → Prop) :
    ν.probability (fun ω => ∃ i, P i ω) ≤ ∑ i, ν.probability (P i) := by
  simp only [Law.probability,← Law.avg_sum]
  refine ν.avg_mono fun ω _ => ?_
  have hnn (i) (_ : i ∈ (univ : Finset ι)) : (0 : ℝ) ≤ if P i ω then 1 else 0 := by
    split <;> norm_num
  split
  next h =>
    obtain ⟨i,hi⟩ := h
    simpa only [if_pos hi] using single_le_sum hnn (mem_univ i)
  exact sum_nonneg hnn

lemma probability_nn (P : Ω → Prop) : 0 ≤ ν.probability P := by
  apply ν.le_avg
  intro ω _
  split <;> norm_num

lemma find_outside {A B C : Ω → Prop} (h : ν.probability B + ν.probability C < ν.probability A) :
    ∃ ω, 0 < ν.mass ω ∧ A ω ∧ ¬ B ω ∧ ¬ C ω := by
  by_contra! hn
  refine h.not_ge ?_
  unfold Law.probability
  rw [← Law.avg_add]
  refine ν.avg_mono fun ω hω => ?_
  have hh := hn ω hω
  split_ifs <;> norm_num
  all_goals tauto

lemma law_cauchy (f g : Ω → ℝ) :
    (ν.avg (fun ω => f ω * g ω))^2 ≤
      ν.avg (fun ω => (f ω)^2) * ν.avg (fun ω => (g ω)^2) := by
  have h := sum_mul_sq_le_sq_mul_sq univ
    (fun ω => Real.sqrt (ν.mass ω) * f ω) (fun ω => Real.sqrt (ν.mass ω) * g ω)
  have he (ω) : Real.sqrt (ν.mass ω) * f ω * (Real.sqrt (ν.mass ω) * g ω) =
      ν.mass ω * (f ω*g ω) := by rw [mul_mul_mul_comm,← sq,Real.sq_sqrt (ν.nn ω)]
  simpa only [he,mul_pow,Real.sq_sqrt (ν.nn _),Law.avg] using h

lemma paley (f : Ω → ℝ) (a : ℝ) (ha : 0 ≤ a) (h : 2*a ≤ ν.avg f) :
    a^2 ≤ ν.probability (fun ω => a ≤ f ω) * ν.avg (fun ω => f ω ^ 2) := by
  let χ := fun ω => if a ≤ f ω then (1 : ℝ) else 0
  have ht : ν.avg f ≤ a + ν.avg (fun ω => χ ω * f ω) := by
    rw [← ν.avg_const a,← ν.avg_add]
    refine ν.avg_mono fun ω _ => ?_
    dsimp [χ];split <;> linarith
  have he : ν.avg (fun ω => χ ω ^ 2) = ν.probability (fun ω => a ≤ f ω) := by
    apply ν.avg_congr
    intro ω _
    simp [χ,ite_pow]
  have hc := law_cauchy ν χ f
  rw [he] at hc
  exact (pow_le_pow_left₀ ha (by linarith : a ≤ ν.avg (fun ω => χ ω * f ω)) 2).trans hc

/-- A dimension-free lower bound for the probability of a large displacement. -/
theorem displacement {R K g : ℝ} (hR : 0 < R) (hK : 0 < K) (hg : 0 < g)
    (f : Ω → ℝ) (hlo : g * R ≤ ν.avg (fun ω => f ω ^ 2))
    (hhi : ν.avg (fun ω => f ω ^ 4) ≤ 16*K * R^2) :
    g^2 / (64*K) ≤ ν.probability (fun ω => g * R / 2 ≤ f ω ^ 2) := by
  have h := paley ν (fun ω => f ω ^ 2) (g*R/2) (by positivity) (by linarith)
  simp only [← pow_mul,show 2*2 = (4:ℕ) from rfl] at h
  have ht := h.trans (mul_le_mul_of_nonneg_left hhi (probability_nn ν _))
  apply (div_le_iff₀ (by positivity : 0 < 64*K)).mpr
  apply le_of_mul_le_mul_right _ (show 0 < R^2 by positivity)
  linarith

#print axioms union_bound
#print axioms displacement
end Cyclic.Orders.Geometric
