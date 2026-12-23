import GowersCS

/-!
The normalized cyclic Fourier transform. Autocorrelation takes the conjugate
on the unshifted factor so that its transform is |hat f|² at the same frequency.
For real functions this is the ordinary autocorrelation in the manuscript.
-/

noncomputable section
open Finset
open scoped BigOperators ComplexConjugate
namespace Cyclic.Gowers
set_option autoImplicit false

variable {H : Type} [AddCommGroup H] [Fintype H] {d : ℕ}

variable {N : ℕ} [NeZero N]

def chi (a x : ZMod N) : ℂ := ZMod.stdAddChar (a*x)

def hat (f : ZMod N → ℂ) (a : ZMod N) : ℂ := 𝔼 x, f x * conj (chi a x)

def autocorr (f : H → ℂ) (t : H) : ℂ := 𝔼 x, conj (f x) * f (x+t)

theorem chi_val (a x : ZMod N) : chi a x = e ((a.val : ℝ)*x.val/N) := by
  unfold chi e
  have he : a*x = ((↑(a.val * x.val)) : ZMod N) := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [he, ZMod.stdAddChar_apply, ZMod.toCircle_natCast,
    Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_natCast,
    Complex.ofReal_natCast, Nat.cast_mul, mul_div_assoc]

theorem e_neg (t : ℝ) : e (-t) = conj (e t) := by
  unfold e
  rw [← Complex.exp_conj]
  simp [map_ofNat]

theorem hat_eq (f : ZMod N → ℂ) (a : ZMod N) :
    hat f a = 𝔼 x, f x * e (-(a.val : ℝ)*x.val/N) := by
  simp only [hat, chi_val, neg_mul, neg_div, e_neg]

@[simp] theorem norm_chi (a x : ZMod N) : ‖chi a x‖ = 1 :=
  AddChar.norm_apply _ _

@[simp] theorem chi_zero (a : ZMod N) : chi a 0 = 1 := by simp [chi]

theorem chi_add (a x y : ZMod N) : chi a (x+y) = chi a x * chi a y := by
  simp [chi, mul_add, AddChar.map_add_eq_mul]

theorem chi_neg (a x : ZMod N) : chi a (-x) = conj (chi a x) := by
  simp only [chi, mul_neg, AddChar.map_neg_eq_conj]

theorem chi_neg_left (a x : ZMod N) : chi (-a) x = conj (chi a x) := by
  simp only [chi, neg_mul, AddChar.map_neg_eq_conj]

theorem chi_sub (a x y : ZMod N) : chi a (x-y) = chi a x * conj (chi a y) := by
  rw [sub_eq_add_neg, chi_add, chi_neg]

theorem chi_orthogonal (x : ZMod N) : (∑ a, chi a x) = if x = 0 then (N : ℂ) else 0 := by
  split_ifs with h
  · simp [h, ZMod.card]
  · simp only [chi, mul_comm _ x]
    exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar N h)

theorem chi_expect (a : ZMod N) : (𝔼 x, chi a x) = if a = 0 then (1 : ℂ) else 0 := by
  have h : (∑ x, chi a x) = ∑ x, chi x a := by simp only [chi, mul_comm a]
  rw [Fintype.expect_eq_sum_div_card, h, chi_orthogonal, ZMod.card]
  split <;> simp [NeZero.ne N]

theorem inversion (f : ZMod N → ℂ) (x : ZMod N) : (∑ a, hat f a * chi a x) = f x := by
  have h (y a : ZMod N) :
      f y * conj (chi a y) * chi a x = f y * chi a (x-y) := by
    rw [chi_sub]; ring
  simp only [hat, expect_mul, h, ← expect_sum_comm, ← mul_sum, chi_orthogonal]
  rw [Fintype.expect_eq_sum_div_card, ZMod.card]
  simp only [sub_eq_zero, mul_ite, mul_zero, sum_ite_eq, mem_univ, if_true]
  exact mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne _))

theorem autocorr_delta (f : H → ℂ) (h : H) :
    autocorr f h = conj (𝔼 x, delta h f x) := by
  simp [autocorr, conj_expect, delta]

theorem hat_autocorr (f : ZMod N → ℂ) (a : ZMod N) :
    hat (autocorr f) a = (‖hat f a‖^2 : ℝ) := by
  let g := fun x => f x * conj (chi a x)
  have h (t x : ZMod N) :
      conj (f x) * f (x+t) * conj (chi a t) = conj (g x * conj (g (x+t))) := by
    have hc : chi a x * conj (chi a x) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_chi, one_pow, Complex.ofReal_one]
    simp only [g, chi_add, map_mul, starRingEnd_apply, star_star]
    rw [← starRingEnd_apply, ← starRingEnd_apply, ← starRingEnd_apply]
    linear_combination -conj (f x) * f (x+t) * conj (chi a t) * hc
  unfold hat autocorr
  simp only [expect_mul, h, ← conj_expect, expect_sq, Complex.conj_ofReal]
  rfl

theorem autocorr_expansion (f : ZMod N → ℂ) (t : ZMod N) :
    autocorr f t = ∑ a, (↑(‖hat f a‖^2) : ℂ) * chi a t := by
  simp only [← hat_autocorr, inversion]

theorem parseval (f : ZMod N → ℂ) :
    (∑ a, ‖hat f a‖^2) = 𝔼 x, ‖f x‖^2 := by
  have h := autocorr_expansion f 0
  apply Complex.ofReal_inj.mp
  simp only [Complex.ofReal_sum, Complex.ofReal_expect]
  simp only [autocorr, add_zero, mul_comm (conj _), Complex.mul_conj,
    Complex.normSq_eq_norm_sq, chi_zero, mul_one] at h
  exact h.symm

theorem U2_fourth (f : ZMod N → ℂ) :
    U 2 f ^ 4 = ∑ a, ‖hat f a‖ ^ 4 := by
  have h := parseval (autocorr f)
  simp only [hat_autocorr, Complex.norm_real, Real.norm_eq_abs, sq_abs, autocorr_delta,
    Complex.norm_conj, ← pow_mul] at h
  change U (1+1) f ^ (2^(1+1)) = _
  rw [U_succ (d := 1) (by decide)]
  simp only [U_one]
  exact h.symm

#print axioms inversion
#print axioms hat_autocorr
#print axioms U2_fourth


theorem spectrum_mass {f : ZMod N → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) :
    (∑ a, ‖hat f a‖^2) ≤ 1 := by
  rw [parseval]
  apply expect_le univ_nonempty
  intro x _
  exact (pow_le_pow_left₀ (norm_nonneg _) (hf x) 2).trans_eq (one_pow _)

theorem U2_correlation {f : ZMod N → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) :
    ∃ a, U 2 f ^ 2 ≤ ‖hat f a‖ := by
  obtain ⟨a, _, ha⟩ := exists_max_image univ (fun a => ‖hat f a‖) univ_nonempty
  refine ⟨a, (pow_le_pow_iff_left₀ (sq_nonneg _) (norm_nonneg _) (show (2:ℕ) ≠ 0 by decide)).mp ?_⟩
  rw [← pow_mul, show (2:ℕ)*2=4 by decide, U2_fourth]
  calc
    _ ≤ ∑ b, ‖hat f a‖ ^ 2 * ‖hat f b‖ ^ 2 := by
      refine sum_le_sum fun b _ => ?_
      rw [show (4:ℕ) = 2 + 2 by decide, pow_add]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (ha b (mem_univ _)) 2)
        (sq_nonneg _)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_of_le_one_right (sq_nonneg _) (spectrum_mass hf)

theorem U_unit (d : ℕ) : U d (fun _ : H => (1:ℂ)) = 1 := by
  apply le_antisymm (U_one_bound _ (fun _ => le_of_eq norm_one))
  simpa only [Fintype.expect_const, norm_one] using U_mean_le d (fun _ : H => (1:ℂ))

theorem U_const (d : ℕ) (c : ℂ) : U d (fun _ : H => c) = ‖c‖ := by
  simpa only [U_unit, mul_one] using U_const_mul d c (fun _ : H => (1:ℂ))

theorem U_chi (hd : 2 ≤ d) (a : ZMod N) : U d (chi a) = 1 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [Nat.add_comm 2 k]
  have h (t : ZMod N) : delta t (chi a) = fun _ => conj (chi a t) := by
    funext x
    rw [delta, chi_add, map_mul, ← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      norm_chi, one_pow, Complex.ofReal_one, one_mul]
  apply (pow_left_inj₀ (U_nonneg _ _) zero_le_one
    (show (2:ℕ)^(k+2) ≠ 0 by positivity)).mp
  rw [U_succ (d := k+1) (Nat.succ_pos _)]
  simp only [h, U_const, Complex.norm_conj, norm_chi, one_pow, Fintype.expect_const]

theorem U_fourier_bound (hd : 2 ≤ d) (f : ZMod N → ℂ) :
    U d f ≤ ∑ a, ‖hat f a‖ := by
  have h := U_sum d (fun a x => hat f a * chi a x)
  simp only [inversion, U_const_mul, U_chi hd, mul_one] at h
  exact h

theorem U_correlation (hd : 2 ≤ d) (f : ZMod N → ℂ) :
    ∃ a, U d f / N ≤ ‖hat f a‖ := by
  obtain ⟨a, _, ha⟩ := exists_max_image univ (fun a => ‖hat f a‖) univ_nonempty
  refine ⟨a, (div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos N))).mpr ?_⟩
  apply le_trans (U_fourier_bound hd f)
  apply le_trans (sum_le_sum ha)
  simp [ZMod.card, mul_comm]

#print axioms U2_correlation
#print axioms U_chi
#print axioms U_correlation
end Cyclic.Gowers
