import OrdersCoefficientsExactFourInitialPhase

/-! Weighted comparison on a Bohr set. Leakage is measured with respect
to the kernel. Neither the kernel peak nor the order of the group is
charged when discarding the complementary event. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.Initial
open Finset Gowers Skew
open Sharp (eps)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p r d e n L : ℕ} [NeZero p] {w : ZMod p → ℝ} {V : Fin e → ZMod p}

lemma compare {R : ℝ} (hR : 0 ≤ R) (hw : ∀ t, 0 ≤ w t) (hm : (𝔼 t, w t) = 1)
    (hl : (𝔼 t, if Bohr V (eps L) t then 0 else w t) ≤ eps L) (f g : ZMod p → ℂ)
    (h : ∀ t, ‖f t - g t‖ ≤ 2) (hb : ∀ t, Bohr V (eps L) t → ‖f t - g t‖ ≤ R) :
    (𝔼 t, (w t:ℂ)*f t).re ≤ (𝔼 t, (w t:ℂ)*g t).re + R + 2*eps L := by
  let err := fun t => if Bohr V (eps L) t then 0 else w t
  have h₀ (t) : w t*(f t).re ≤ w t*(g t).re + w t*R + 2*err t := by
    have he : (f t).re - (g t).re ≤ ‖f t-g t‖ := by
      rw [← Complex.sub_re]
      exact Complex.re_le_norm _
    by_cases ht : Bohr V (eps L) t
    · rw [show err t = 0 from if_pos ht,mul_zero,add_zero,← mul_add]
      exact mul_le_mul_of_nonneg_left (by linarith only [he,hb t ht]) (hw t)
    · rw [show err t = w t from if_neg ht,mul_comm 2,← mul_add,← mul_add]
      exact mul_le_mul_of_nonneg_left (by linarith only [he,h t,hR]) (hw t)
  have h₁ := expect_le_expect (s := univ) (fun t _ => h₀ t)
  rw [expect_add_distrib,expect_add_distrib,← expect_mul,← mul_expect,hm,one_mul] at h₁
  simp only [Complex.re_expect,Complex.re_ofReal_mul]
  exact h₁.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hl (by norm_num)))

lemma high {U : Fin d → ZMod p} {ξ : ZMod p}
    (hn : 2 ≤ n) (hd : d ≤ 2^(2*n)) (hL : 10*n ≤ L)
    (hu : ∀ i, U i ∈ Set.range V) (hξ : InBox U n ξ)
    (hw : ∀ t, 0 ≤ w t) (hm : (𝔼 t, w t) = 1)
    (hl : (𝔼 t, if Bohr V (eps L) t then 0 else w t) ≤ eps L) :
    1/2 ≤ (𝔼 t, (w t:ℂ)*chi ξ t).re := by
  have hb (t) (ht : Bohr V (eps L) t) : ‖1-chi ξ t‖ ≤ 1/8 := by
    have ht' : Bohr U (eps (5*(2*n))) t := by
      intro i
      obtain ⟨j,hj⟩ := hu i
      rw [← hj]
      exact (ht j).trans (eps_le (by omega))
    have hξ' : InBox U (2*n) ξ := by
      obtain ⟨z,hz,he⟩ := hξ
      exact ⟨z,fun i => (hz i).trans (Nat.pow_le_pow_right (by decide) (by omega)),he⟩
    rw [norm_sub_rev]
    exact (chi_center_le ξ t).trans (by
      linarith only [ProductKernel.box_shift (by omega) hd hξ' ht'])
  have ht (t) : ‖1-chi ξ t‖ ≤ 2 := (norm_sub_le _ _).trans (by simp; norm_num)
  have he := compare (by norm_num : (0:ℝ) ≤ 1/8) hw hm hl (fun _ => 1) (chi ξ) ht hb
  simp only [mul_one,← Complex.ofReal_expect,hm,Complex.ofReal_one,Complex.one_re] at he
  have hε : eps L ≤ 1/8 := (eps_le (by omega : 3 ≤ L)).trans (by norm_num [eps])
  linarith only [he,hε]

lemma row_bound {f : ZMod p → ℂ} (hf : Bdd f) (a t : ZMod p) : ‖rowTest f a t‖ ≤ 1 := by
  rw [rowTest,Complex.norm_conj]
  exact (RCLike.norm_expect_le (K := ℂ)).trans
    (expect_le univ_nonempty (fun _ _ => delta_unit (delta_unit hf t) a _))

lemma transfer {f : ZMod p → ℂ} (hf : Bdd f)
    (S : ZMod p → Prop) (t : ZMod p) (g j : ZMod p → ℂ) {R : ℝ}
    (hR : 0 ≤ R) (h : ∀ a, S a → ‖g a-j a‖ ≤ R) :
    ‖(𝔼 a, if S a then rowTest f a t*g a else 0) -
      (𝔼 a, if S a then rowTest f a t*j a else 0)‖ ≤ R := by
  rw [← expect_sub_distrib]
  apply (RCLike.norm_expect_le (K := ℂ)).trans
  apply expect_le univ_nonempty
  intro a _
  by_cases ha : S a
  · simp only [ha,if_true,← mul_sub,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (row_bound hf a t)).trans (h a ha)
  · simpa only [ha,if_false,sub_zero,norm_zero] using hR

#print axioms high
#print axioms transfer
end Cyclic.Orders.NearFour.Exact.Initial
end
