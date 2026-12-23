import SharpCoordChar

/-! Normalized Fourier analysis in arbitrary grid dimension. Frequencies here
are grid-valued. Integral labels reduce to grid labels without a change of sign. -/
noncomputable section
namespace Cyclic.Sharp
open Finset
open scoped BigOperators ComplexConjugate
set_option autoImplicit false
variable {p d : ℕ} [NeZero p]

def gridHat (f : Grid p d → ℂ) (k : Grid p d) : ℂ := 𝔼 x, f x * conj (char k x)

lemma hat_eq (f : Grid p d → ℂ) (k : Z d) : hat f k = gridHat f (red p k) := rfl

theorem inversion (f : Grid p d → ℂ) (x : Grid p d) :
    (∑ k, gridHat f k * char k x) = f x := by
  have h (y k : Grid p d) :
      f y * conj (char k y) * char k x = f y * char k (x-y) := by
    rw [char_sub]; ring
  simp only [gridHat, expect_mul,h,← expect_sum_comm,← mul_sum,char_sum]
  rw [Fintype.expect_eq_sum_div_card]
  simp only [sub_eq_zero, mul_ite, mul_zero, sum_ite_eq, mem_univ, if_true]
  exact mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne _))

theorem hat_autocorr (f : Grid p d → ℂ) (k : Grid p d) :
    gridHat (Gowers.autocorr f) k = (↑(‖gridHat f k‖^2) : ℂ) := by
  let g := fun x => f x * conj (char k x)
  have h (t x : Grid p d) :
      conj (f x) * f (x+t) * conj (char k t) = conj (g x * conj (g (x+t))) := by
    simp only [g,char_add,map_mul,starRingEnd_apply,star_star]
    rw [← starRingEnd_apply,← starRingEnd_apply,← starRingEnd_apply]
    linear_combination -conj (f x) * f (x+t) * conj (char k t) * char_mul_conj k x
  unfold gridHat Gowers.autocorr
  simp only [expect_mul,h,← Gowers.conj_expect,Gowers.expect_sq,Complex.conj_ofReal]
  rfl

theorem autocorr_expansion (f : Grid p d → ℂ) (t : Grid p d) :
    Gowers.autocorr f t = ∑ k, (↑(‖gridHat f k‖^2) : ℂ) * char k t := by
  simp only [← hat_autocorr,inversion]

/-- With the derivative convention f(x) conjugate(f(x+t)), the character
in the expansion is conjugated. Testing against the positive phase picks k. -/
theorem delta_expansion (f : Grid p d → ℂ) (t : Grid p d) :
    (𝔼 x, Gowers.delta t f x) = ∑ k, (↑(‖gridHat f k‖^2) : ℂ) * conj (char k t) := by
  have h := congrArg (starRingEnd ℂ) (autocorr_expansion f t)
  rw [Gowers.autocorr_delta] at h
  simpa only [Complex.conj_conj,map_sum,map_mul,Complex.conj_ofReal] using h

theorem delta_char (f : Grid p d → ℂ) (k : Grid p d) :
    (𝔼 t, (𝔼 x, Gowers.delta t f x) * char k t) = (↑(‖gridHat f k‖^2) : ℂ) := by
  have h := congrArg (starRingEnd ℂ) (hat_autocorr f k)
  simpa only [gridHat,Gowers.autocorr_delta,Gowers.conj_expect,map_mul,Complex.conj_conj,
    Complex.conj_ofReal] using h

theorem delta_phase (f : Grid p d → ℂ) (k : Z d) :
    (𝔼 t, (𝔼 x, Gowers.delta t f x) * phase k t) = (↑(‖hat f k‖^2) : ℂ) :=
  delta_char f (red p k)

theorem parseval (f : Grid p d → ℂ) :
    (∑ k, ‖gridHat f k‖^2) = 𝔼 x, ‖f x‖^2 := by
  have h := autocorr_expansion f 0
  apply Complex.ofReal_inj.mp
  simp only [Complex.ofReal_sum,Complex.ofReal_expect]
  simp only [Gowers.autocorr,add_zero,mul_comm (conj _),Complex.mul_conj,
    Complex.normSq_eq_norm_sq,char_zero,mul_one] at h
  exact h.symm

theorem U2_fourth (f : Grid p d → ℂ) :
    Gowers.U 2 f ^ 4 = ∑ k, ‖gridHat f k‖ ^ 4 := by
  have h := parseval (Gowers.autocorr f)
  simp only [hat_autocorr,Complex.norm_real,Real.norm_eq_abs,sq_abs,Gowers.autocorr_delta,
    Complex.norm_conj,← pow_mul] at h
  change Gowers.U (1+1) f ^ (2^(1+1)) = _
  rw [Gowers.U_succ (d := 1) (by decide)]
  simp only [Gowers.U_one]
  exact h.symm

theorem gridHat_le_U2 (f : Grid p d → ℂ) (k : Grid p d) :
    ‖gridHat f k‖ ≤ Gowers.U 2 f := by
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (Gowers.U_nonneg _ _) (by decide : 4 ≠ 0)).mp
  rw [U2_fourth]
  exact single_le_sum (f := fun i => ‖gridHat f i‖ ^ 4) (fun i _ => by positivity) (mem_univ k)

theorem hat_le_U2 (f : Grid p d → ℂ) (k : Z d) : ‖hat f k‖ ≤ Gowers.U 2 f :=
  gridHat_le_U2 f (red p k)

theorem spectrum_mass {f : Grid p d → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) :
    (∑ k, ‖gridHat f k‖^2) ≤ 1 := by
  rw [parseval]
  exact expect_le univ_nonempty fun x _ =>
    (pow_le_pow_left₀ (norm_nonneg _) (hf x) 2).trans_eq (one_pow _)

theorem U2_correlation {f : Grid p d → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) :
    ∃ k, Gowers.U 2 f ^ 2 ≤ ‖gridHat f k‖ := by
  obtain ⟨k, _, hk⟩ := exists_max_image univ (fun a => ‖gridHat f a‖) univ_nonempty
  refine ⟨k,(pow_le_pow_iff_left₀ (sq_nonneg _) (norm_nonneg _) (by decide : (2:ℕ) ≠ 0)).mp ?_⟩
  rw [← pow_mul,show (2:ℕ)*2=4 by decide,U2_fourth]
  calc
    _ ≤ ∑ j, ‖gridHat f k‖ ^ 2 * ‖gridHat f j‖ ^ 2 := by
      refine sum_le_sum fun j _ => ?_
      rw [show (4:ℕ) = 2+2 by decide,pow_add]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hk j (mem_univ _)) 2)
        (sq_nonneg _)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_of_le_one_right (sq_nonneg _) (spectrum_mass hf)

#print axioms inversion
#print axioms delta_phase
#print axioms parseval
#print axioms U2_fourth
#print axioms U2_correlation
end Cyclic.Sharp
