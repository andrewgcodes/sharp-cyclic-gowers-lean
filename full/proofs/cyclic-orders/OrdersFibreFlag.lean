import OrdersFibreFlagNarrow

/-! Approximation on the narrow neighbourhood forces exact membership
in the ordinary frequency box. Outside it we charge only the leakage. -/
noncomputable section
namespace Cyclic.Orders.Flag
open Finset Gowers
open NearFour.Exact (Kernel Bohr InBox center)
open Sharp (eps)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p d n r L A C t : ℕ}

variable [NeZero p] {V : Fin d → ZMod p} {w : ZMod p → ℝ}

theorem real_part_of_norm (hw : Kernel V n L w) (ξ : ZMod p)
    (h : ∀ y, Bohr V (eps n) y → ‖chi ξ y - 1‖ ≤ 1/4) :
    3/4 - 2*eps n ≤ (𝔼 y, (w y:ℂ) * chi ξ y).re := by
  have hh (y : ZMod p) :
      3/4*w y - 2*(if Bohr V (eps n) y then 0 else w y) ≤ w y*(chi ξ y).re := by
    by_cases hy : Bohr V (eps n) y
    · rw [if_pos hy,mul_zero,sub_zero,mul_comm (w y)]
      have he := (Complex.abs_re_le_norm _).trans (h y hy)
      rw [Complex.sub_re,Complex.one_re] at he
      exact mul_le_mul_of_nonneg_right (by linarith only [(abs_le.mp he).1]) (hw.pos y).le
    · rw [if_neg hy]
      have he := (abs_le.mp ((Complex.abs_re_le_norm _).trans (norm_chi ξ y).le)).1
      linarith only [mul_le_mul_of_nonneg_left he (hw.pos y).le,hw.pos y]
  rw [Complex.re_expect]
  simp only [Complex.re_ofReal_mul]
  apply le_trans _ (expect_le_expect (s := univ) (fun y _ => hh y))
  rw [expect_sub_distrib,← mul_expect,← mul_expect,hw.mean,mul_one]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left hw.leakage (by norm_num)) _

theorem support_of_norm (hw : Kernel V n L w) (hn : 5 ≤ n) (ξ : ZMod p)
    (h : ∀ y, Bohr V (eps n) y → ‖chi ξ y - 1‖ ≤ 1/4) : InBox V L ξ := by
  apply hw.support
  intro hz
  have hh := real_part_of_norm hw ξ h
  rw [hz,Complex.zero_re] at hh
  have he := NearFour.Exact.ProductKernel.eps_antitone hn
  rw [show eps 5 = 1/32 by norm_num [eps]] at he
  linarith only [he,hh]

theorem support_of_close (hw : Kernel V n L w) (hn : 5 ≤ n) (ξ : ZMod p)
    (h : ∀ y, Bohr V (eps n) y → ∃ j : ℤ, |(ξ.val:ℝ)*y.val/p - j| ≤ 1/50) :
    InBox V L ξ := by
  refine support_of_norm hw hn ξ fun y hy => ?_
  obtain ⟨j,hj⟩ := h y hy
  have he := Control.Period.phase_step ((ξ.val:ℝ)*y.val/p - j)
  have hh : e ((ξ.val:ℝ)*y.val/p - j) = chi ξ y := by
    rw [sub_eq_add_neg,← Int.cast_neg,e_int,chi_val]
  rw [hh,Real.norm_eq_abs] at he
  linarith only [he,hj]

#check @support_of_close
#print axioms real_part_of_norm
#print axioms support_of_norm
#print axioms support_of_close
end Cyclic.Orders.Flag
end
