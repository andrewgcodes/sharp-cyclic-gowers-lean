import SharpShortApprox

/-! Transfer of the finite-grid rank estimate to continuous functions.
We approximate before selecting the grid, and use Bessel's inequality
to transfer the mass back without paying for the selected set's size. -/

noncomputable section
namespace Cyclic.Sharp
open MeasureTheory UnitAddTorus Finset
set_option autoImplicit false
variable {d k j n : ℕ}

namespace Transfer

lemma power (k : ℕ) (f : Torus d → ℂ) :
    torusU k f ^ (2^k) = ‖torusAvg k f‖ := by
  simpa only [Nat.cast_pow,Nat.cast_ofNat,torusU] using
    Real.rpow_inv_natCast_pow (norm_nonneg (torusAvg k f)) (show (2:ℕ)^k ≠ 0 by positivity)

lemma eps_step (n : ℕ) : eps (n+1) < eps n := by
  unfold eps
  exact one_div_lt_one_div_of_lt (by positivity)
    (pow_lt_pow_right₀ (by norm_num) (Nat.lt_succ_self _))

lemma positive_gap (k n : ℕ) : 0 < eps n ^ (2^k) - eps (n+1) ^ (2^k) :=
  sub_pos.mpr (pow_lt_pow_left₀ (eps_step n) (by unfold eps; positivity) (by positivity))

lemma uniform_integral {v : Torus d → ℝ} {r : ℝ} (h : ∀ x, 0 ≤ v x) (hv : ∀ x, v x ≤ r) :
    (∫ x, v x ∂haar d) ≤ r := by
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall h) (integrable_const r)
    (Filter.Eventually.of_forall hv)).trans_eq ?_
  simp

lemma keep_power {f g : Torus d → ℂ} (hf : Continuous f) (hg : Continuous g)
    (h₁ : ∀ x, ‖f x‖ ≤ 1) (h₂ : ∀ x, ‖g x‖ ≤ 1) (hu : eps n ≤ torusU k f)
    (he : ∀ x, ‖f x - g x‖ ≤ (eps n^(2^k) - eps (n+1)^(2^k)) / (2:ℝ)^k) :
    eps (n+1) ≤ torusU k g := by
  have h := (torusAvg_dist k f g hf.measurable hg.measurable h₁ h₂).trans
    (mul_le_mul_of_nonneg_left (uniform_integral (fun _ => norm_nonneg _) he) (by positivity))
  rw [mul_div_cancel₀ _ (by positivity)] at h
  have hpow := (pow_le_pow_left₀ (by unfold eps; positivity) hu ((2:ℕ)^k)).trans_eq (power k f)
  apply (pow_le_pow_iff_left₀ (by unfold eps; positivity) (by unfold torusU; positivity)
    (show (2:ℕ)^k ≠ 0 by positivity)).mp
  rw [power]
  linarith only [h,hpow,norm_sub_norm_le (torusAvg k f) (torusAvg k g)]

lemma keep_mass {f g : Torus d → ℂ} (hf : Continuous f) (hg : Continuous g)
    (h₁ : ∀ x, ‖f x‖ ≤ 1) (h₂ : ∀ x, ‖g x‖ ≤ 1)
    (he : ∀ x, ‖f x-g x‖ ≤ eps n/8) {W : Finset (Z d)}
    (hm : eps n ≤ mass (mFourierCoeff g) W) :
    eps (n+2) ≤ mass (mFourierCoeff f) W := by
  have hfn := MemLp.of_bound (μ := haar d) (p := 2) hf.aestronglyMeasurable 1
    (Filter.Eventually.of_forall h₁)
  have hgn := MemLp.of_bound (μ := haar d) (p := 2) hg.aestronglyMeasurable 1
    (Filter.Eventually.of_forall h₂)
  have hp : eps n ≤ 1 := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
    (one_le_pow₀ (by norm_num)) |>.trans_eq (by norm_num)
  have hh (x) : ‖g x - f x‖^2 ≤ eps n/8 := by
    rw [norm_sub_rev,sq]
    exact (mul_le_of_le_one_right (norm_nonneg _) ((he x).trans (by linarith))).trans (he x)
  have ht := uniform_integral (v := fun x => ‖g x - f x‖^2) (fun _ => sq_nonneg _) hh
  have hsq := torus_mass_le f g hfn hgn W
  rw [show eps (n+2) = eps n / 4 by rw [eps,eps,pow_add,div_div]; norm_num]
  linarith only [hsq,hm,ht,show 0 ≤ eps n by unfold eps; positivity]

theorem continuous_of_trig (h : TrigRank k j) : ContinuousRank k j := by
  obtain ⟨C,hC⟩ := h
  let b := C*2^j + 2*C+2
  refine ⟨b,?_⟩
  intro n hn d f hf h₁ hu
  let η := min ((eps n^(2^k) - eps (n+1)^(2^k)) / (2:ℝ)^k) (eps (C*(n+1))/8)
  have hη : 0 < η := lt_min (div_pos (positive_gap k n) (by positivity)) (by unfold eps; positivity)
  obtain ⟨S,c,hg,he⟩ := trig_approx f hf h₁ hη
  have htg := trig_continuous S c
  have hpow := keep_power hf htg h₁ hg hu (fun x => (he x).trans (min_le_left _ _))
  obtain ⟨W,hr,hm⟩ := hC (n+1) (by omega) S c hg hpow
  have hmass := keep_mass hf htg h₁ hg (fun x => (he x).trans (min_le_right _ _)) hm
  refine ⟨W,hr.trans ?_,le_trans ?_ hmass⟩
  · refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : n+1 ≤ 2*n) j)).trans ?_
    rw [mul_pow,← mul_assoc]
    exact Nat.mul_le_mul_right _ (by unfold b; omega)
  · have hle : C*(n+1)+2 ≤ b*n := by
      unfold b
      nlinarith [Nat.zero_le (C*2^j*n)]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hle)

end Transfer

theorem continuous_rank (h : FiniteRank k j) : ContinuousRank k j :=
  Transfer.continuous_of_trig (trig_rank h)

#print axioms torusU_exact
#print axioms Transfer.continuous_of_trig
#print axioms continuous_rank
end Cyclic.Sharp
end
