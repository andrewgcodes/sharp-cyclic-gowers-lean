import OrdersWeylGridWave

/-! A Cauchy inequality in the first index costs only the diagonal
probability of the second index. The two lengths may differ arbitrarily. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.WeylGrid
open Finset Gowers
open Sharp (eps)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false

open Denom.Scalar (phase phase_sub norm_phase)

variable {I J : ℕ} {ζ θ : ℝ}

lemma rows (f : Fin I → Fin J → ℂ) :
    (↑(𝔼 i, ‖𝔼 j, f i j‖ ^ 2) : ℂ) =
      𝔼 j, 𝔼 k, 𝔼 i, f i j * conj (f i k) := by
  simp only [Complex.ofReal_expect,← Complex.normSq_eq_norm_sq,← Complex.mul_conj,
    conj_expect,Fintype.expect_mul_expect]
  rw [expect_comm]
  refine expect_congr rfl fun j _ => ?_
  rw [expect_comm]

lemma cols (b : Fin J → ℂ) (θ : ℝ) (j k : Fin J) :
    (𝔼 i : Fin I, b j * phase (i.val*(j.val*θ)) *
      conj (b k * phase (i.val*(k.val*θ)))) =
      b j * conj (b k) * wave I (((j.val:ℝ)-k.val)*θ) := by
  rw [wave,mul_expect]
  refine expect_congr rfl fun i _ => ?_
  rw [map_mul,sub_mul,mul_sub,phase_sub]
  ring

variable [NeZero I] [NeZero J]

lemma offdiag (b : Fin J → ℂ) (hb : ∀ j, ‖b j‖ ≤ 1)
    (hζ : 0 < ζ) (hIJ : (J:ℝ) ≤ I*ζ) (hfar : ¬Near J ζ θ) (j k : Fin J) :
    ‖b j * conj (b k) * wave I (((j.val:ℝ)-k.val)*θ)‖ ≤
      (if j = k then (1:ℝ) else 0) + 1/(J:ℝ) := by
  rw [norm_mul,norm_mul,Complex.norm_conj]
  apply (mul_le_of_le_one_left (norm_nonneg _) (mul_le_one₀ (hb j) (norm_nonneg _) (hb k))).trans
  by_cases h : j = k
  · subst k
    simp only [sub_self,zero_mul,wave_zero,norm_one]
    exact le_add_of_nonneg_right (by positivity)
  · rw [if_neg h,zero_add]
    exact wave_offdiag hζ hIJ hfar h

lemma row_bound (b : Fin J → ℂ) (hb : ∀ j, ‖b j‖ ≤ 1)
    (hζ : 0 < ζ) (hIJ : (J:ℝ) ≤ I*ζ) (hfar : ¬Near J ζ θ) :
    (𝔼 i : Fin I, ‖𝔼 j, b j * phase (i.val*(j.val*θ))‖^2) ≤ 2/(J:ℝ) := by
  apply (le_abs_self _).trans
  rw [← Real.norm_eq_abs,← Complex.norm_real,rows]
  simp_rw [cols]
  apply (RCLike.norm_expect_le (K:=ℂ)).trans
  apply expect_le univ_nonempty
  intro j _
  apply (RCLike.norm_expect_le (K:=ℂ)).trans
  apply (expect_le_expect (fun k _ => offdiag b hb hζ hIJ hfar j k)).trans
  rw [expect_add_distrib,Fintype.expect_const,Fintype.expect_eq_sum_div_card,
    Fintype.card_fin]
  simp [div_eq_mul_inv,two_mul]

theorem block_bound (a : Fin I → ℂ) (b : Fin J → ℂ)
    (ha : ∀ i, ‖a i‖ ≤ 1) (hb : ∀ j, ‖b j‖ ≤ 1)
    (hζ : 0 < ζ) (hIJ : (J:ℝ) ≤ I*ζ) (hfar : ¬Near J ζ θ) :
    ‖𝔼 i, 𝔼 j, a i * b j * e (i.val*(j.val*θ))‖ ^ 2 ≤ 2/(J:ℝ) := by
  let g : Fin I → ℂ := fun i => 𝔼 j, b j * phase (i.val*(j.val*θ))
  have hc := complex_CS g (fun i => conj (a i))
  simp only [Complex.conj_conj,Complex.norm_conj] at hc
  have ha' : (𝔼 i, ‖a i‖^2) ≤ 1 :=
    expect_le univ_nonempty (fun i _ => pow_le_one₀ (norm_nonneg _) (ha i))
  have hg : 0 ≤ 𝔼 i, ‖g i‖^2 := expect_nonneg (fun _ _ => sq_nonneg _)
  apply le_trans _ (row_bound b hb hζ hIJ hfar)
  apply le_trans _ (hc.trans (mul_le_of_le_one_right hg ha'))
  apply le_of_eq
  congr 2
  refine expect_congr rfl fun i _ => ?_
  rw [mul_comm (g i)]
  unfold g
  rw [mul_expect]
  refine expect_congr rfl fun j _ => ?_
  rw [phase_eq,mul_assoc]

#print axioms block_bound
end Cyclic.Orders.NearFour.Exact.WeylGrid
end
