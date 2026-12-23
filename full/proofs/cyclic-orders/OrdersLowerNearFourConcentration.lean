import OrdersLowerNearFourKernel

/-! The origin already contributes one to the unnormalized mass.
On the exceptional set a single small factor is enough to bound
the entire sum, since the logarithm of the group order is controlled. -/
noncomputable section
namespace Cyclic.Orders.NearFour.WordProof
open Finset
open scoped Classical Pointwise
set_option autoImplicit false
variable {G : Type} [AddCommGroup G] [Fintype G] {T : Finset (Fourier.Char G)}
  {R : ℕ} {δ : ℝ}

lemma kernel_nn (T : Finset (Fourier.Char G)) (R : ℕ) (w : G) : 0 ≤ kernel T R w :=
  pow_nonneg (prod_nonneg fun x _ => single_nonneg x w) _

lemma kernel_mass (T : Finset (Fourier.Char G)) (R : ℕ) : 1 ≤ ∑ w, kernel T R w := by
  have h := single_le_sum (s := univ) (f := kernel T R) (fun i _ => kernel_nn T R i)
    (mem_univ (0:G))
  simpa only [kernel,single_zero,prod_const_one,one_pow] using h

lemma leakage (hd : 0 ≤ δ) {x : Fourier.Char G} (hx : x ∈ T)
    {w : G} (hw : δ < ‖x w - 1‖) (R : ℕ) :
    kernel T R w ≤ Real.exp (-((R:ℝ)*(δ^2/4))) := by
  have hp : (∏ z ∈ T, single z w) ≤ single x w := by
    rw [← prod_erase_mul _ _ hx]
    exact mul_le_of_le_one_left (single_nonneg _ _) (prod_le_one
      (fun z _ => single_nonneg z w) (fun z _ => single_le z w))
  have he : single x w ≤ Real.exp (-(δ^2/4)) := by
    rw [single_loss]
    refine le_trans ?_ (Real.add_one_le_exp _)
    linarith only [pow_le_pow_left₀ hd hw.le 2]
  rw [← mul_neg,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (prod_nonneg fun z _ => single_nonneg z w) (hp.trans he) R

lemma kernel_positive (hd : 0 ≤ δ) (hR : Real.log (Fintype.card G) + 4 ≤ (R:ℝ)*(δ^2/4))
    (y : Fourier.Char G)
    (hy : ∀ w : G, (∀ x ∈ T, ‖x w - 1‖ ≤ δ) → ‖y w - 1‖ ≤ 1/2) :
    (∑ w, y w * (kernel T R w:ℂ)) ≠ 0 := by
  let u := (R:ℝ)*(δ^2/4)
  have hbad : (Fintype.card G:ℝ) * Real.exp (-u) < 1/4 := by
    rw [Real.exp_neg,← div_eq_mul_inv,div_lt_iff₀ (Real.exp_pos _)]
    have h : (Fintype.card G:ℝ) * Real.exp 4 ≤ Real.exp u := by
      have h' := Real.exp_le_exp.mpr hR
      rwa [Real.exp_add,Real.exp_log (by positivity)] at h'
    linarith only [h,mul_lt_mul_of_pos_left (by linarith [Real.add_one_le_exp (4:ℝ)] :
      4 < Real.exp 4) (by positivity : (0:ℝ) < Fintype.card G)]
  have hpt (w : G) : kernel T R w / 2 ≤ (y w).re * kernel T R w + 2 * Real.exp (-u) := by
    have hnn := kernel_nn T R w
    by_cases h : ∀ x ∈ T, ‖x w - 1‖ ≤ δ
    · have hr := Complex.re_le_norm (1-y w)
      rw [Complex.sub_re,Complex.one_re,norm_sub_rev] at hr
      have hlow : 1/2 ≤ (y w).re := by linarith only [hr,hy w h]
      linarith only [mul_le_mul_of_nonneg_right hlow hnn,Real.exp_pos (-u)]
    push Not at h
    obtain ⟨x,hx,hx'⟩ := h
    have he : kernel T R w ≤ Real.exp (-u) := leakage hd hx hx' R
    have hr := Complex.re_le_norm (-(y w))
    rw [Complex.neg_re,norm_neg,AddChar.norm_apply] at hr
    linarith only [he,hnn,mul_le_mul_of_nonneg_right hr hnn]
  intro hz
  have hreal := congrArg Complex.re hz
  simp only [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,
    sub_zero,Complex.zero_re] at hreal
  have hs := sum_le_sum (s := univ) (fun w _ => hpt w)
  rw [← sum_div,sum_add_distrib,hreal,zero_add,sum_const,card_univ,nsmul_eq_mul] at hs
  linarith only [hs,hbad,kernel_mass T R]

#print axioms kernel_positive
end Cyclic.Orders.NearFour.WordProof
end
