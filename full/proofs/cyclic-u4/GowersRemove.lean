import GowersPositive

/-! Remove the selector by pairing with the autocorrelation of the test.
The nonnegative spectrum retains the selected term. -/
noncomputable section
open Finset
open scoped BigOperators
namespace Cyclic.Gowers.Glue
set_option autoImplicit false

variable {α β : Type} {τ γ ε J L : ℝ}
variable {p k d m : ℕ} [NeZero p]

open scoped Classical ComplexConjugate

theorem shift_cosine (g : ZMod p → ℝ) (b y : ZMod p) :
    (𝔼 t, autocorrR g (y+t) * cosine b t) = spectrum g b * cosine b y := by
  have he : (𝔼 t, (↑(autocorrR g (y+t)) : ℂ) * conj (chi b t)) =
      ↑(spectrum g b) * chi b y := by
    rw [← hat_autocorrR, hat, expect_mul]
    refine Fintype.expect_equiv (Equiv.addLeft y) _ _ fun t => ?_
    change _ = ↑(autocorrR g (y+t)) * conj (chi b (y+t)) * chi b y
    rw [chi_add, map_mul]
    have hn : chi b y * conj (chi b y) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_chi, one_pow, Complex.ofReal_one]
    linear_combination - (↑(autocorrR g (y+t)) : ℂ) * conj (chi b t) * hn
  simpa only [Complex.re_expect, Complex.re_ofReal_mul, Complex.conj_re, cosine] using
    congrArg Complex.re he

theorem shiftselect (i : Fin (d+1)) (f : ZMod p → ℝ) (U : X p d → Prop)
    (ξ : X p d → ZMod p) (a : X p d) (y : ZMod p) :
    selected i f U ξ (axis i a y) =
    𝔼 t, S f (axis i a (y+t)) * (if U a then cosine (ξ a) t else 0) := by
  rw [selected_axis]
  by_cases hu : U a
  · simp only [hu,if_true,S_axis,shift_cosine,freqMass]
  · simp [hu]

theorem paired_lower {f : ZMod p → ℝ} (hf : unit f) (a : X p d) (b : ZMod p)
    (V : ZMod p → ℝ) (P : Prop) :
    (if P then freqMass f a b * coeff V b else 0)^2 ≤
    𝔼 t, autocorrR (faceFn f a) t * autocorrR V t := by
  have he := autocorrR_pair (faceFn f a) V 1
  simp only [one_mul] at he
  rw [he]
  apply le_trans _ (single_le_sum (s := univ)
    (fun j _ => mul_nonneg (spectrum_nonneg (faceFn f a) j) (spectrum_nonneg V j)) (mem_univ b))
  by_cases h : P
  · rw [if_pos h, mul_pow]
    apply mul_le_mul _ _ (sq_nonneg _) (spectrum_nonneg _ _)
    · rw [sq]
      exact mul_le_of_le_one_right (mass_nn _ _ _) (mass_le hf _ _)
    · rw [coeff_eq, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) _
  · rw [if_neg h, zero_pow (by decide : (2:ℕ) ≠ 0)]
    exact mul_nonneg (spectrum_nonneg _ _) (spectrum_nonneg _ _)

omit [NeZero p] in
theorem remove_unit {B : X p k → ℝ} (hB : unit B) (i : Fin k) (u : ZMod p) :
    unit (remove i u B) := by
  intro x
  rw [remove,abs_mul]
  exact mul_le_one₀ (hB _) (abs_nonneg _) (hB _)

theorem remove_mean (i : Fin (d+1)) (f : ZMod p → ℝ) (B : X p (d+1) → ℝ) :
    (𝔼 u, ip (S f) (remove i u B)) =
    𝔼 a, 𝔼 t, autocorrR (faceFn f a) t * autocorrR (B ∘ axis i a) t := by
  simp only [ip_axis i]
  simp only [ip, Function.comp_def, remove, axis_same, update_axis, S_axis]
  rw [expect_comm]
  refine expect_congr rfl fun a _ => ?_
  rw [expect_comm]
  exact expect_congr rfl fun t _ => (mul_expect _ _ _).symm

theorem remove_selector {f : ZMod p → ℝ} (hf : unit f)
    (i : Fin (d+1)) (U : X p d → Prop) (ξ : X p d → ZMod p) (B : X p (d+1) → ℝ) :
    ∃ u, ip (selected i f U ξ) B ^ 2 ≤ ip (S f) (remove i u B) := by
  have he : ip (selected i f U ξ) B ^ 2 ≤ 𝔼 u, ip (S f) (remove i u B) := by
    rw [selected_ip, remove_mean]
    let F := fun a => if U a then freqMass f a (ξ a) * coeff (B ∘ axis i a) (ξ a) else 0
    have hh : (𝔼 a, F a)^2 ≤ 𝔼 a, F a ^ 2 := by
      have h := expect_mul_sq_le_sq_mul_sq univ F (fun _ => 1)
      simpa using h
    apply hh.trans
    exact expect_le_expect fun a _ => paired_lower hf a (ξ a) _ (U a)
  obtain ⟨u,_,hu⟩ := exists_le_of_le_expect univ_nonempty he
  exact ⟨u,hu⟩

#print axioms shiftselect
#print axioms remove_selector
end Cyclic.Gowers.Glue
