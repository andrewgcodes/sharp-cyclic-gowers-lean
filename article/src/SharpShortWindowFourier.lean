import SharpShortWindowInterval

/-! The window and every coordinatewise product of windows are positive
convex combinations of additive characters. -/
noncomputable section
namespace Cyclic.Sharp.Obstruction.Window
open Finset Coord
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p r : ℕ} [NeZero p]

lemma coeff_nonneg (k : ZMod p) : 0 ≤ coeff k := div_nonneg (sq_nonneg _) (density_pos _).le

lemma coeff_zero (p : ℕ) [NeZero p] : coeff (0 : ZMod p) = density p := by
  have h (x : ZMod p) : Gowers.chi 0 x = 1 := by simp [Gowers.chi]
  have he : Gowers.hat (fun x : ZMod p => (cut x : ℂ)) 0 = density p := by
    simp only [Gowers.hat,h,map_one,mul_one,density,Complex.ofReal_expect]
  rw [coeff,he,Complex.norm_real,Real.norm_of_nonneg (density_pos _).le,sq,
    mul_div_cancel_right₀ _ (density_pos _).ne']

lemma expansion (t : ZMod p) :
    (w t : ℂ) = ∑ k, (coeff k : ℂ) * Gowers.chi k t := by
  have h := Gowers.autocorr_expansion (fun x : ZMod p => (cut x : ℂ)) t
  rw [Gowers.autocorr] at h
  simp only [Complex.conj_ofReal] at h
  rw [w,Complex.ofReal_div,Complex.ofReal_expect]
  simp only [Complex.ofReal_mul,h,coeff,Complex.ofReal_div,div_mul_eq_mul_div,← sum_div]

lemma coeff_sum (p : ℕ) [NeZero p] : (∑ k : ZMod p, coeff k) = 1 := by
  have h := expansion (0 : ZMod p)
  rw [w_zero] at h
  exact Complex.ofReal_injective (by simpa only [Complex.ofReal_sum,Gowers.chi_zero,mul_one] using h.symm)

lemma weight_nonneg (k : Grid p r) : 0 ≤ weight k := prod_nonneg fun _ _ => coeff_nonneg _

lemma weight_sum (p r : ℕ) [NeZero p] : (∑ k : Grid p r, weight k) = 1 := by
  unfold weight
  rw [← Fintype.prod_sum (fun _ : Fin r => fun k : ZMod p => coeff k)]
  simp only [coeff_sum,prod_const_one]

lemma weight_zero (p r : ℕ) [NeZero p] : (1/4:ℝ)^r ≤ weight (0 : Grid p r) := by
  simp only [weight,Pi.zero_apply,coeff_zero,prod_const,card_univ,Fintype.card_fin]
  exact pow_le_pow_left₀ (by norm_num) (density_lower _) _

theorem W_expansion (x : Grid p r) : (W x : ℂ) = ∑ k : Grid p r, (weight k : ℂ) * char k x := by
  simp only [W,Complex.ofReal_prod,expansion]
  rw [Fintype.prod_sum]
  simp only [prod_mul_distrib,weight,Complex.ofReal_prod,char]

#print axioms expansion
#print axioms W_expansion
#print axioms weight_sum
end Cyclic.Sharp.Obstruction.Window
end
