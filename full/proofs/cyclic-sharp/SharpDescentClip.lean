import SharpDescentLip
import SharpLinkApprox

/-! Projection onto the chosen Fourier modes and clipping on the unit
disk. The correlation loss is independent of the number of terms. -/
noncomputable section
namespace Cyclic.Sharp.Readout
open MeasureTheory UnitAddTorus Finset
open scoped ComplexConjugate
set_option autoImplicit false

variable {d : ℕ} {f : Torus d → ℂ}

lemma trig_pair (h : MemLp f 2 (haar d)) (W : Finset (Z d)) (c : Poly d) :
    (∫ x, f x * conj (trig W c x) ∂haar d) =
      ∑ k ∈ W, conj (c k) * mFourierCoeff f k := by
  have he (x : Torus d) : f x * conj (trig W c x) =
      ∑ k ∈ W, conj (c k) * (mFourier (-k) x * f x) := by
    rw [trig,map_sum,mul_sum]
    apply sum_congr rfl
    intro k _
    rw [map_mul,mFourier_neg]
    ring
  simp_rw [he]
  rw [integral_finsetSum]
  · simp only [integral_const_mul,coeff_integral]
  · intro k _
    exact (coeff_integrable h (-k)).const_mul _

def projection (W : Finset (Z d)) (f : Torus d → ℂ) := trig W (mFourierCoeff f)

lemma projection_cont (W : Finset (Z d)) (f : Torus d → ℂ) : Continuous (projection W f) :=
  trig_continuous _ _

lemma projection_pair (h : MemLp f 2 (haar d)) (W : Finset (Z d)) :
    (∫ x, f x * conj (projection W f x) ∂haar d) = (mass (mFourierCoeff f) W : ℂ) := by
  rw [projection,trig_pair h,mass,Complex.ofReal_sum]
  apply sum_congr rfl
  intro k _
  rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]

lemma projection_energy (W : Finset (Z d)) (f : Torus d → ℂ) :
    (∫ x, ‖projection W f x‖^2 ∂haar d) = mass (mFourierCoeff f) W := by
  have h : MemLp (projection W f) 2 (haar d) :=
    (projection_cont W f).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  have e (x : Torus d) : ((‖projection W f x‖^2 : ℝ):ℂ) =
      projection W f x * conj (projection W f x) := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
  simp_rw [e]
  unfold projection at h
  rw [projection,trig_pair h,mass,Complex.ofReal_sum]
  apply sum_congr rfl
  intro k hk
  rw [trig_coeff _ _ hk,mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]

lemma clip_error (z : ℂ) : ‖z/2 - Coord.clip (z/2)‖ ≤ ‖z‖^2/4 := by
  rcases le_or_gt ‖z/2‖ 1 with h|h
  · rw [Coord.clip_eq h,sub_self,norm_zero]; positivity
  obtain ⟨hc,he⟩ := Coord.clip_out h
  have hh : z/2 - Coord.clip (z/2) = (‖z/2‖ - 1) • Coord.clip (z/2) := by
    rw [sub_smul,one_smul,← he]
  rw [hh,norm_smul,hc,mul_one,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr h),norm_div,
    Complex.norm_ofNat]
  linarith only [sq_nonneg (‖z‖-1)]

lemma clip_pair_error (hf : AEStronglyMeasurable f (haar d))
    (hb : ∀ᵐ x ∂haar d, ‖f x‖ ≤ 1) (W : Finset (Z d)) :
    ‖(∫ x, f x * conj (projection W f x / 2) ∂haar d) -
      (∫ x, f x * conj (Coord.clip (projection W f x / 2)) ∂haar d)‖ ≤
      mass (mFourierCoeff f) W / 4 := by
  let Q := projection W f
  have hq := projection_cont W f
  have hcont : Continuous (fun x => Q x / 2) := hq.div_const _
  have hcc : Continuous (fun x => Coord.clip (Q x / 2)) :=
    Assembly.clip_continuous.comp hcont
  have hfg {g : Torus d → ℂ} (hg : Continuous g) :
      Integrable (fun x => f x * conj (g x)) (haar d) := by
    apply ((Complex.continuous_conj.comp hg).integrable_of_hasCompactSupport
      (μ := haar d) (HasCompactSupport.of_compactSpace _)).bdd_mul hf hb
  have hsq : Integrable (fun x => ‖Q x‖^2) (haar d) :=
    (hq.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← integral_sub (hfg hcont) (hfg hcc),← projection_energy W f,← integral_div]
  apply norm_integral_le_of_norm_le (hsq.div_const 4)
  filter_upwards [hb] with x hx
  change ‖f x * conj (Q x / 2) - f x * conj (Coord.clip (Q x / 2))‖ ≤ _
  rw [← mul_sub,← map_sub,norm_mul,Complex.norm_conj]
  exact (mul_le_of_le_one_left (norm_nonneg _) hx).trans (clip_error _)

theorem correlation (hf : AEStronglyMeasurable f (haar d))
    (hb : ∀ᵐ x ∂haar d, ‖f x‖ ≤ 1) (W : Finset (Z d)) :
    mass (mFourierCoeff f) W / 4 ≤
      ‖∫ x, f x * conj (Coord.clip (projection W f x / 2)) ∂haar d‖ := by
  have hm : 0 ≤ mass (mFourierCoeff f) W := sum_nonneg (fun _ _ => sq_nonneg _)
  have hh := clip_pair_error hf hb W
  have he : (∫ x, f x * conj (projection W f x / 2) ∂haar d) =
      (mass (mFourierCoeff f) W : ℂ) / 2 := by
    simp only [map_div₀,map_ofNat,← mul_div_assoc,integral_div,
      projection_pair (MemLp.of_bound hf 1 hb)]
  rw [he] at hh
  have hl := (norm_sub_norm_le _ _).trans hh
  rw [norm_div,Complex.norm_ofNat,Complex.norm_real,Real.norm_of_nonneg hm] at hl
  linarith only [hl]

#print axioms projection_energy
#print axioms correlation

end Cyclic.Sharp.Readout
