import OrdersCoefficientsExactFourDefs
import GowersOrthogonality

/-! Both directions of the autocorrelation identity for complex
inputs. In the Gowers.delta convention the backward differences
are conjugated for the positive Fourier expansion. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Finset Gowers
open Sharp (eps)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p n : ℕ} [NeZero p] {f : ZMod p → ℂ}
  {D S : ZMod p → Prop} {ξ : ZMod p → ZMod p} {P : Finset (ZMod p)}

omit [NeZero p] in
lemma delta_comm (f : ZMod p → ℂ) (a t : ZMod p) :
    delta a (delta t f) = delta t (delta a f) := by
  funext x
  simp only [delta,map_mul,starRingEnd_apply,star_star,add_right_comm x a t]
  ring

omit [NeZero p] in
lemma delta_unit (hf : Bdd f) (a : ZMod p) : Bdd (delta a f) := by
  intro x
  rw [delta,norm_mul,Complex.norm_conj]
  exact mul_le_one₀ (hf x) (norm_nonneg _) (hf _)

lemma rowTest_left (f : ZMod p → ℂ) (a t : ZMod p) :
    rowTest f a t = autocorr (delta t f) a := (autocorr_delta _ _).symm

lemma rowTest_right (f : ZMod p → ℂ) (a t : ZMod p) :
    rowTest f a t = autocorr (delta a f) t := by
  rw [rowTest,delta_comm,autocorr_delta]

lemma row_shift (f : ZMod p → ℂ) (a x t : ZMod p) :
    rowTest f a t * chi (-x) t =
      ∑ i, (↑(‖hat (delta a f) (x+i)‖^2) : ℂ) * chi i t := by
  rw [rowTest_right,autocorr_expansion,sum_mul,← Equiv.sum_comp (Equiv.addLeft x)]
  apply sum_congr rfl
  intro i _
  rw [show (Equiv.addLeft x) i = x+i from rfl,mul_assoc,show chi (x+i) t * chi (-x) t = chi i t by
    rw [chi,chi,← AddChar.map_add_eq_mul,← add_mul,show x+i+ -x=i by abel];rfl]

lemma RowMass.line (h : RowMass n D f ξ P) {a : ZMod p} (ha : D a) (w : ZMod p → ℝ)
    (hw : ∀ ν, ∃ b : ℝ, 0 ≤ b ∧ (𝔼 t, (w t:ℂ)*chi ν t) = (b:ℂ))
    (hh : ∀ ν ∈ P, 1/2 ≤ (𝔼 t, (w t:ℂ)*chi ν t).re) :
    eps n/2 ≤ (𝔼 t, (w t:ℂ)*(rowTest f a t * chi (-ξ a) t)).re := by
  have he (t) := row_shift f a (ξ a) t
  simp only [he,mul_sum,expect_sum_comm,Complex.re_sum]
  have hterm (i) :
      (𝔼 t, (w t:ℂ) * (↑(‖hat (delta a f) (ξ a+i)‖^2)*chi i t)).re =
      ‖hat (delta a f) (ξ a+i)‖^2 * (𝔼 t, (w t:ℂ)*chi i t).re := by
    simp only [mul_left_comm (w _ : ℂ) (↑(‖hat (delta a f) (ξ a+i)‖^2):ℂ),
      ← mul_expect,Complex.re_ofReal_mul]
  simp only [hterm]
  rw [div_eq_mul_one_div]
  apply (mul_le_mul_of_nonneg_right (h a ha) (by norm_num : (0:ℝ) ≤ 1/2)).trans
  rw [sum_mul]
  apply le_trans (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hh i hi) (sq_nonneg _))
  apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
  intro i _ _
  obtain ⟨b,hb,heq⟩ := hw i
  rw [heq,Complex.ofReal_re]
  exact mul_nonneg (sq_nonneg _) hb

theorem RowMass.test (h : RowMass n D f ξ P) (hS : ∀ a, S a → D a) (w : ZMod p → ℝ)
    (hw : ∀ ν, ∃ b : ℝ, 0 ≤ b ∧ (𝔼 t, (w t:ℂ)*chi ν t) = (b:ℂ))
    (hh : ∀ ν ∈ P, 1/2 ≤ (𝔼 t, (w t:ℂ)*chi ν t).re) :
    eps n/2 * Cube.pr S ≤ (𝔼 t, (w t:ℂ)*
      (𝔼 a, if S a then rowTest f a t * chi (-ξ a) t else 0)).re := by
  simp only [pr_expect,mul_expect]
  rw [expect_comm,Complex.re_expect]
  apply expect_le_expect
  intro a _
  by_cases ha : S a
  · simp only [ha,if_true,mul_one]
    exact h.line (hS a ha) w hw hh
  · simp [ha]

#check RowMass.test
#print axioms RowMass.test
end Cyclic.Orders.NearFour.Exact
end
