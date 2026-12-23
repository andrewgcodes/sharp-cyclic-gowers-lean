import U3Network

/-! A uniform law on the spectrum has Fourier coefficients of modulus
at least one half at every point satisfying the short-arc condition. -/

noncomputable section
open Finset
open scoped Classical Pointwise ComplexConjugate
namespace Cyclic.U3Network
open Cube (len)
set_option autoImplicit false

variable {p : ℕ} [NeZero p]

lemma arc_coeff (Ω : Finset (Plane p)) (hΩ : Ω.Nonempty) (x : Plane p)
    (h : ∀ θ ∈ Ω, ‖chi θ x - 1‖ ≤ 1/2) :
    1/2 ≤ ‖coeff (uniform Ω hΩ) x‖ := by
  let P := uniform Ω hΩ
  have he : coeff P x - 1 = ∑ θ, (P.mass θ : ℂ) * (chi θ x - 1) := by
    simp only [coeff,integral,mul_sub,mul_one,sum_sub_distrib,← Complex.ofReal_sum,
      P.total,Complex.ofReal_one]
    exact congrArg (fun z : ℂ => z-1) (sum_congr rfl (fun θ _ => by rw [chi_swap x θ]))
  have hm : ‖coeff P x - 1‖ ≤ 1/2 := by
    rw [he]
    apply (norm_sum_le _ _).trans
    apply le_trans _ (P.avg_of_le (f := fun θ => ‖chi θ x - 1‖)
      (fun θ hθ => h θ (uniform_on hΩ θ hθ)))
    unfold Law.avg
    exact le_of_eq (sum_congr rfl (fun θ _ => by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (P.nn _)]))
  have ht := norm_sub_norm_le (1:ℂ) (coeff P x)
  rw [norm_one,norm_sub_rev] at ht
  change 1/2 ≤ ‖coeff P x‖
  linarith

theorem arc_count (Ω T : Finset (Plane p))
    (hs : ∀ θ ∈ Ω, ∀ x ∈ T, ‖chi θ x - 1‖ ≤ 1/2) :
    len T * len Ω ≤ 4 * (p:ℝ)^2 := by
  rcases Ω.eq_empty_or_nonempty with rfl | hΩ
  · simp [len]
  have he : len T * (1/2:ℝ)^2 ≤ ∑ x, ‖coeff (uniform Ω hΩ) x‖^2 := by
    calc
      _ = ∑ _ ∈ T, (1/2:ℝ)^2 := by rw [sum_const,nsmul_eq_mul]; rfl
      _ ≤ ∑ x ∈ T, ‖coeff (uniform Ω hΩ) x‖^2 :=
        sum_le_sum (fun x hx => pow_le_pow_left₀ (by norm_num)
          (arc_coeff Ω hΩ x (fun θ hθ => hs θ hθ x hx)) 2)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  rw [parseval,uniform_self,← div_eq_mul_inv,le_div_iff₀ (Cube.len_pos hΩ)] at he
  linarith

#print axioms arc_count

end Cyclic.U3Network
end
