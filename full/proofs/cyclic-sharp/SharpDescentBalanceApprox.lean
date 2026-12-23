import SharpShortApprox

/-! Approximation at the identity by finite sums of Haar Fourier
components of a Banach-valued continuous map. First use a continuous
nonnegative kernel adapted to the map, then approximate that scalar
kernel uniformly by a trigonometric polynomial. -/
noncomputable section
namespace Cyclic.Sharp.Balance
open MeasureTheory UnitAddTorus Finset
set_option autoImplicit false

variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [CompleteSpace E]

def component (A : C(Torus d,E)) (m : Z d) : E :=
  ∫ t, mFourier m t • A t ∂haar d

omit [CompleteSpace E] [NormedSpace ℝ E] in
lemma weighted_integrable (A : C(Torus d,E)) {u : Torus d → ℂ} (hu : Continuous u) :
    Integrable (fun t => u t • A t) (haar d) :=
  (hu.smul A.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [CompleteSpace E] in
lemma trig_integral (A : C(Torus d,E)) (W : Finset (Z d)) (c : Poly d) :
    (∫ t, trig W c t • A t ∂haar d) = ∑ m ∈ W, c m • component A m := by
  simp only [trig,sum_smul,mul_smul]
  rw [integral_finsetSum]
  · simp only [integral_smul,component]
  · intro i _
    exact (weighted_integrable A (mFourier i).continuous).smul (c i)

omit [NormedSpace ℝ E] [NormedSpace ℂ E] [CompleteSpace E] in
lemma bump (A : C(Torus d,E)) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : Torus d → ℝ, Continuous u ∧ (∀ t, 0 ≤ u t) ∧ (∫ t, u t ∂haar d) = 1 ∧
      ∀ t, u t ≠ 0 → ‖A 0-A t‖ ≤ ε := by
  let f := fun t => max (ε-‖A 0 - A t‖) 0
  have h : Continuous f := (continuous_const.sub (continuous_const.sub A.continuous).norm).max
    continuous_const
  have h₀ (t) : 0 ≤ f t := le_max_right _ _
  let Z := ∫ t, f t ∂haar d
  have hp : 0 < Z := h.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (HasCompactSupport.of_compactSpace _) h₀ (x := 0) (by simp [f,hε.ne',hε.le])
  refine ⟨fun t => f t/Z,h.div_const _,fun t => div_nonneg (h₀ _) hp.le,?_,?_⟩
  · rw [integral_div]
    exact div_self hp.ne'
  intro t ht
  by_contra! hl
  have he : f t = 0 := max_eq_right (by linarith)
  exact ht (by simp only [he,zero_div])

lemma bump_close (A : C(Torus d,E)) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : Torus d → ℂ, Continuous u ∧
      ‖A 0 - (∫ t, u t • A t ∂haar d)‖ ≤ ε := by
  obtain ⟨u,hu,hn,hm,he⟩ := bump A hε
  let v := fun t => (u t:ℂ)
  have hv : Continuous v := Complex.continuous_ofReal.comp hu
  have hh : (∫ t, v t • A 0 ∂haar d) = A 0 := by
    rw [integral_smul_const]
    simp only [v,integral_complex_ofReal,hm,Complex.ofReal_one,one_smul]
  refine ⟨v,hv,?_⟩
  have hi : Integrable u (haar d) :=
    hu.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ha : Integrable (fun t => v t • A 0) (haar d) :=
    (hv.smul continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  conv_lhs => arg 1; lhs; rw [← hh]
  rw [← integral_sub ha (weighted_integrable A hv)]
  refine (norm_integral_le_of_norm_le (hi.mul_const ε) ?_).trans_eq ?_
  · apply Filter.Eventually.of_forall
    intro t
    rw [← smul_sub,norm_smul,show ‖v t‖ = u t by
      rw [show v t = (u t:ℂ) from rfl,Complex.norm_real,Real.norm_of_nonneg (hn _)]]
    by_cases ht : u t = 0
    · rw [ht,zero_mul,zero_mul]
    exact mul_le_mul_of_nonneg_left (he t ht) (hn _)
  · rw [integral_mul_const,hm,one_mul]

theorem component_approx (A : C(Torus d,E)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (W : Finset (Z d)) (c : Poly d), dist (A 0) (∑ m ∈ W, c m • component A m) ≤ ε := by
  obtain ⟨u,hu,hc⟩ := bump_close A (half_pos hε)
  let η := ε/2/(‖A‖+1)
  have hp : 0 < η := by unfold η; positivity
  obtain ⟨W,c,he⟩ := trig_dense u hu hp
  refine ⟨W,c,?_⟩
  rw [dist_eq_norm_sub,← trig_integral]
  apply le_trans (norm_sub_le_norm_sub_add_norm_sub _ (∫ t, u t • A t ∂haar d) _)
  apply (add_le_add hc _).trans (add_halves ε).le
  rw [← integral_sub (weighted_integrable A hu) (weighted_integrable A (trig_continuous W c))]
  have h (t) : ‖u t • A t - trig W c t • A t‖ ≤ ε/2 := by
    rw [← sub_smul,norm_smul]
    have h₀ : ‖A t‖ ≤ ‖A‖+1 := (A.norm_coe_le_norm _).trans (le_add_of_nonneg_right zero_le_one)
    exact (mul_le_mul (he t) h₀ (norm_nonneg _) hp.le).trans_eq (div_mul_cancel₀ _ (by positivity))
  simpa only [probReal_univ,mul_one] using
    norm_integral_le_of_norm_le_const (μ := haar d) (Filter.Eventually.of_forall h)

#print axioms component_approx

end Cyclic.Sharp.Balance
