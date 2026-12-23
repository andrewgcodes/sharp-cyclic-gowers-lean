import GowersFourier

/-!
Real autocorrelations on an arbitrary coordinate and their spectra.
-/

noncomputable section
open Finset
open scoped BigOperators ComplexConjugate
namespace Cyclic.Gowers
set_option autoImplicit false

variable {H : Type} [AddCommGroup H] [Fintype H] {d : ℕ}

variable {N : ℕ} [NeZero N]

def realFace (i : Fin d) (f : H → ℝ) (h : Fin d → H) (x : H) : ℝ :=
  ∏ w ∈ (univ.erase i).powerset, f (vertex h x w)

def autocorrR (f : H → ℝ) (t : H) := 𝔼 x, f x * f (x+t)

def spectrum (f : ZMod N → ℝ) (a : ZMod N) := ‖hat (fun x => ↑(f x)) a‖ ^ 2

omit [Fintype H] in
theorem realFace_cast (i : Fin d) (f : H → ℝ) (h : Fin d → H) (x : H) :
    (↑(realFace i f h x) : ℂ) = face i (fun _ y => ↑(f y)) h x := by
  simp only [face, realFace, Complex.ofReal_prod, twist_real]

omit [Fintype H] in
theorem realFace_bound (i : Fin d) {f : H → ℝ} (hf : ∀ x, |f x| ≤ 1) (h : Fin d → H)
    (x : H) : |realFace i f h x| ≤ 1 := by
  rw [realFace, abs_prod]
  exact prod_le_one (fun _ _ => abs_nonneg _) (fun _ _ => hf _)

theorem S_bound {f : H → ℝ} (hf : ∀ x, |f x| ≤ 1) (h : Fin d → H) : |S f h| ≤ 1 := by
  apply le_trans (abs_expect_le _ _)
  refine expect_le univ_nonempty fun x _ => ?_
  rw [abs_prod]
  exact prod_le_one (fun _ _ => abs_nonneg _) (fun _ _ => hf _)

theorem S_update (i : Fin d) (f : H → ℝ) (h : Fin d → H) (t : H) :
    S f (Function.update h i t) = autocorrR (realFace i f h) t := by
  apply Complex.ofReal_inj.mp
  rw [S_cast, autocorrR, Complex.ofReal_expect]
  refine expect_congr rfl fun x _ => ?_
  rw [cube_split]
  simp only [← realFace_cast, Complex.conj_ofReal, Complex.ofReal_mul]

theorem S_mean (hd : 0 < d) (f : H → ℝ) :
    (𝔼 h : Fin d → H, S f h) = U d (fun x => ↑(f x)) ^ (2^d) := by
  apply Complex.ofReal_inj.mp
  rw [U_pow hd, Complex.ofReal_expect]
  simp only [S_cast, mixed]

theorem S_mul_translate (f g : H → ℝ) (h : Fin d → H) :
    (𝔼 t, S (fun x => f x * g (x+t)) h) = S f h * S g h := by
  let F := fun y => ∏ w, g (vertex h y w)
  have he (x t : H) (w : Finset (Fin d)) : vertex h x w + t = vertex h (x+t) w := by
    unfold vertex
    abel
  unfold S
  simp only [he, prod_mul_distrib]
  rw [expect_comm, Fintype.expect_mul_expect]
  refine expect_congr rfl fun x _ => ?_
  exact Fintype.expect_equiv (Equiv.addLeft x) _ _ (fun _ => rfl)

theorem S_mul (hd : 0 < d) (f g : H → ℝ) :
    (𝔼 t, U d (fun x => (↑(f x * g (x+t)) : ℂ)) ^ (2^d)) =
    𝔼 h : Fin d → H, S f h * S g h := by
  simp only [← S_mean hd]
  rw [expect_comm]
  simp only [S_mul_translate]

theorem autocorrR_cast (f : H → ℝ) (t : H) :
    (↑(autocorrR f t) : ℂ) = autocorr (fun x => ↑(f x)) t := by
  simp only [autocorrR, autocorr, Complex.ofReal_expect, Complex.conj_ofReal,
    Complex.ofReal_mul]

theorem spectrum_nonneg (f : ZMod N → ℝ) (a : ZMod N) : 0 ≤ spectrum f a := sq_nonneg _

theorem spectrum_even (f : ZMod N → ℝ) (a : ZMod N) : spectrum f (-a) = spectrum f a := by
  have he : hat (fun x => ↑(f x)) (-a) = conj (hat (fun x => ↑(f x)) a) := by
    simp [hat, chi_neg_left, conj_expect]
  rw [spectrum, he, Complex.norm_conj, spectrum]

theorem spectrum_le_one {f : ZMod N → ℝ} (hf : ∀ x, |f x| ≤ 1) :
    (∑ a, spectrum f a) ≤ 1 :=
  spectrum_mass (fun x => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hf x)

theorem hat_autocorrR (f : ZMod N → ℝ) (a : ZMod N) :
    hat (fun t => ↑(autocorrR f t)) a = ↑(spectrum f a) := by
  simp only [autocorrR_cast, hat_autocorr, spectrum]

theorem hat_S_update (i : Fin d) (f : ZMod N → ℝ) (h : Fin d → ZMod N) (a : ZMod N) :
    hat (fun t => ↑(S f (Function.update h i t))) a = ↑(spectrum (realFace i f h) a) := by
  simp only [S_update, hat_autocorrR]

theorem spectral_update (i : Fin d) {f : ZMod N → ℝ} (hf : ∀ x, |f x| ≤ 1)
    (h : Fin d → ZMod N) :
    (∀ a, 0 ≤ spectrum (realFace i f h) a) ∧ (∑ a, spectrum (realFace i f h) a) ≤ 1 ∧
    ∀ t, (↑(S f (Function.update h i t)) : ℂ) =
      ∑ a, ↑(spectrum (realFace i f h) a) * chi a t := by
  refine ⟨spectrum_nonneg _, spectrum_le_one (realFace_bound i hf h), fun t => ?_⟩
  rw [S_update, autocorrR_cast]
  exact autocorr_expansion _ _

theorem autocorrR_chi (f : ZMod N → ℝ) (a : ZMod N) :
    (𝔼 t, ↑(autocorrR f t) * chi a t) = ↑(spectrum f a) := by
  have h := hat_autocorrR f (-a)
  simpa only [hat, chi_neg_left, starRingEnd_apply, star_star, spectrum_even] using h

theorem autocorrR_pair (f g : ZMod N → ℝ) (c : ZMod N) :
    (𝔼 t, autocorrR f t * autocorrR g (c*t)) =
      ∑ a, spectrum f (c*a) * spectrum g a := by
  apply Complex.ofReal_inj.mp
  have hg (t : ZMod N) :
      (↑(autocorrR g (c*t)) : ℂ) = ∑ a, ↑(spectrum g a) * chi (c*a) t := by
    rw [autocorrR_cast, autocorr_expansion]
    refine sum_congr rfl fun a _ => ?_
    rw [chi, chi, ← mul_assoc, mul_comm a c]
    rfl
  have hm (a t : ZMod N) : (↑(autocorrR f t) : ℂ) * (↑(spectrum g a) * chi (c*a) t) =
      ↑(autocorrR f t) * chi (c*a) t * ↑(spectrum g a) := by ring
  simp only [Complex.ofReal_expect, Complex.ofReal_sum, Complex.ofReal_mul, hg, mul_sum, hm,
    expect_sum_comm, ← expect_mul, autocorrR_chi]

theorem autocorrR_pair_inv [Fact (Nat.Prime N)] (f g : ZMod N → ℝ) {c : ZMod N}
    (hc : c ≠ 0) :
    (𝔼 t, autocorrR f t * autocorrR g (c*t)) =
      ∑ a, spectrum f a * spectrum g (c⁻¹*a) := by
  rw [autocorrR_pair]
  exact Fintype.sum_equiv (Equiv.mulLeft₀ c hc) _ _ (fun a => by simp [hc])

#print axioms S_update
#print axioms S_mul
#print axioms spectral_update
#print axioms autocorrR_pair_inv
end Cyclic.Gowers
