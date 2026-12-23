import GowersTransfer

/-! Definiteness in orders at least two and the complex-to-real reduction. -/

noncomputable section
open Finset
open scoped BigOperators ComplexConjugate
namespace Cyclic.Gowers
set_option autoImplicit false

variable {H : Type} [AddCommGroup H] [Fintype H] {d : ℕ}

theorem U_mono_step (d : ℕ) (f : H → ℂ) : U d f ≤ U (d+1) f := by
  apply (pow_le_pow_iff_left₀ (U_nonneg _ _) (U_nonneg _ _)
    (show (2:ℕ)^(d+1) ≠ 0 by positivity)).mp
  rw [U_sq, pow_succ, pow_mul, U_pow_norm]
  simpa only [map_one, mul_one, norm_one, one_pow, Fintype.expect_const, mixed] using
    complex_CS (fun h : Fin d → H => 𝔼 x, cube (fun _ => f) h x) (fun _ => 1)

theorem U_mono {k : ℕ} (hd : d ≤ k) (f : H → ℂ) : U d f ≤ U k f := by
  induction hd with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (U_mono_step _ f)

theorem U_zero (d : ℕ) : U d (fun _ : H => 0) = 0 := by
  simpa using U_const (H := H) d 0

theorem U_pos (hd : 2 ≤ d) {f : H → ℂ} (hf : f ≠ 0) : 0 < U d f := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hf
  have hh : 0 < 𝔼 x, ‖f x‖ ^ 2 :=
    expect_pos' (fun _ _ => sq_nonneg _) ⟨x,mem_univ x, pow_pos (norm_pos_iff.mpr hx) 2⟩
  have he : (𝔼 x, delta 0 f x) = ↑(𝔼 x, ‖f x‖^2) := by
    simp only [delta, add_zero, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_expect]
  have h0 : 0 < U 1 (delta 0 f) := by
    rw [U_one, he, Complex.norm_real, Real.norm_of_nonneg hh.le]
    exact hh
  apply lt_of_lt_of_le _ (U_mono hd f)
  have hp : 0 < U (1+1) f ^ (2^(1+1)) := by
    rw [U_succ (by decide)]
    exact expect_pos' (fun _ _ => pow_nonneg (U_nonneg _ _) _)
      ⟨0,mem_univ _, pow_pos h0 _⟩
  exact lt_of_not_ge fun he' => by
    have hu := le_antisymm he' (U_nonneg _ _)
    change 0 < U 2 f ^ 4 at hp
    simp [hu] at hp

theorem U_eq_zero_iff (hd : 2 ≤ d) (f : H → ℂ) : U d f = 0 ↔ f = 0 := by
  refine ⟨fun h => by_contra fun hn => (U_pos hd hn).ne' h, ?_⟩
  intro h
  rw [h]
  exact U_zero _

theorem U_real_or_imag (d : ℕ) (f : H → ℂ) :
    U d f / 2 ≤ U d (fun x => ↑(f x).re) ∨ U d f / 2 ≤ U d (fun x => ↑(f x).im) := by
  have h := U_add_le d (fun x => ↑(f x).re) (fun x => Complex.I * ↑(f x).im)
  have he (x : H) : (↑(f x).re : ℂ) + Complex.I * ↑(f x).im = f x := by
    rw [mul_comm, Complex.re_add_im]
  simp only [he, U_const_mul, Complex.norm_I, one_mul] at h
  by_cases hr : U d f / 2 ≤ U d (fun x => ↑(f x).re)
  · exact Or.inl hr
  · exact Or.inr (by linarith)

section
omit [AddCommGroup H]

theorem corr_conj (f g : H → ℂ) :
    corr (fun x => conj (f x)) g = corr f (fun x => conj (g x)) := by
  unfold corr
  rw [← Complex.norm_conj (𝔼 x, conj (f x) * g x), conj_expect]
  simp

theorem corr_component {f g : H → ℂ} {r : H → ℝ} {z c : ℂ}
    (h : ∀ x, z * r x = f x + c * conj (f x)) (hz : ‖z‖ = 2) (hc : ‖c‖ = 1) :
    corr (fun x => ↑(r x)) g ≤ max (corr f g) (corr f (fun x => conj (g x))) := by
  have he : z * (𝔼 x, (↑(r x) : ℂ) * g x) =
      (𝔼 x, f x * g x) + c * (𝔼 x, conj (f x) * g x) := by
    rw [mul_expect, mul_expect, ← expect_add_distrib]
    refine expect_congr rfl fun x _ => ?_
    rw [← mul_assoc, h, add_mul, mul_assoc c]
  have hi := norm_add_le (𝔼 x, f x * g x) (c * (𝔼 x, conj (f x) * g x))
  rw [← he, norm_mul, hz, norm_mul c, hc, one_mul] at hi
  rw [← corr_conj]
  unfold corr
  exact (mul_le_mul_iff_right₀ (show (0:ℝ) < 2 by norm_num)).mp
    (hi.trans (by rw [two_mul]; exact add_le_add (le_max_left _ _) (le_max_right _ _)))

theorem corr_re (f g : H → ℂ) :
    corr (fun x => ↑(f x).re) g ≤ max (corr f g) (corr f (fun x => conj (g x))) := by
  apply corr_component (z := 2) (c := 1) _ (by norm_num) norm_one
  intro x
  apply Complex.ext <;> simp
  ring

theorem corr_im (f g : H → ℂ) :
    corr (fun x => ↑(f x).im) g ≤ max (corr f g) (corr f (fun x => conj (g x))) := by
  apply corr_component (z := 2*Complex.I) (c := -1) _ (by rw [norm_mul]; simp) (by simp)
  intro x
  apply Complex.ext <;> simp
  ring

end

theorem real_reduction {R : (H → ℂ) → Prop} {δ η : ℝ} (d : ℕ)
    (hr : ∀ r : H → ℝ, (∀ x, |r x| ≤ 1) → δ/2 ≤ U d (fun x => ↑(r x)) →
      ∃ g, R g ∧ η ≤ corr (fun x => ↑(r x)) g)
    (hc : ∀ g, R g → R (fun x => conj (g x)))
    {f : H → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) (hu : δ ≤ U d f) :
    ∃ g, R g ∧ η ≤ corr f g := by
  have hs (g : H → ℂ) (hg : R g)
      (h : η ≤ max (corr f g) (corr f (fun x => conj (g x)))) :
      ∃ g, R g ∧ η ≤ corr f g := by
    rcases le_max_iff.mp h with he|he
    · exact ⟨_,hg,he⟩
    · exact ⟨_,hc _ hg,he⟩
  rcases U_real_or_imag d f with h|h
  · obtain ⟨g,hg,he⟩ := hr (fun x => (f x).re)
      (fun x => (Complex.abs_re_le_norm _).trans (hf x)) (by linarith)
    exact hs g hg (he.trans (corr_re _ _))
  · obtain ⟨g,hg,he⟩ := hr (fun x => (f x).im)
      (fun x => (Complex.abs_im_le_norm _).trans (hf x)) (by linarith)
    exact hs g hg (he.trans (corr_im _ _))

#print axioms U_mono
#print axioms U_eq_zero_iff
#print axioms real_reduction
end Cyclic.Gowers
