import OrdersFibreExactFourRates

/-! Strictly positive kernels for arbitrary finite lists of ordinary
frequencies. Both the width and the inverse regularity radius are
at most 2^(25*n), even with repetitions or zero frequencies. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Finset Gowers
open Sharp (eps)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p d : ℕ}

variable [NeZero p] {U : Fin d → ZMod p} {m n L : ℕ} {w : ZMod p → ℝ}

namespace ProductKernel

lemma linear_center (u : Fin d → ZMod p) (z : Fin d → ℤ) :
    ZMod.toAddCircle (∑ i, z i • u i) =
      ((∑ i, (z i:ℝ) * center (u i) : ℝ) : UnitAddCircle) := by
  let π : ℝ →+ UnitAddCircle := QuotientAddGroup.mk' _
  change _ = π _
  rw [map_sum,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← zsmul_eq_mul,map_zsmul,map_zsmul]
  exact congrArg (z i • ·) (center_circle (u i)).symm

lemma box_shift (hn : 2 ≤ n) (hd : d ≤ 2^n) {a : ZMod p} (ha : InBox U n a)
    {x : ZMod p} (hx : Bohr U (eps (5*n)) x) :
    |center (a*x)| ≤ 1/64 := by
  obtain ⟨z,hz,rfl⟩ := ha
  let u := fun i => U i*x
  have hw : |∑ i, (z i:ℝ) * center (u i)| ≤ 1/64 := by
    apply (abs_sum_le_sum_abs _ _).trans
    have h (i) : |(z i:ℝ) * center (u i)| ≤ 2^n * eps (5*n) := by
      rw [abs_mul,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
      exact mul_le_mul (by exact_mod_cast hz i) (hx i) (abs_nonneg _) (by positivity)
    apply (sum_le_sum (s := univ) (fun i _ => h i)).trans
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc]
    apply (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hd : (d:ℝ) ≤ 2^n) (by positivity : (0:ℝ) ≤ 2^n))
      (by unfold eps; positivity : 0 ≤ eps (5*n))).trans
    rw [← pow_add,show 5*n = n+n+3*n by omega,shift_bits]
    exact (eps_antitone (by omega : 6 ≤ 3*n)).trans (by norm_num [eps])
  have he : (∑ i, z i • U i)*x = ∑ i, z i • u i := by
    rw [sum_mul]
    simp only [u,zsmul_eq_mul,mul_assoc]
  rw [he,center_unique (linear_center u z) (by linarith only [hw])]
  exact hw

lemma high_coefficient (hn : 2 ≤ n) (hd : d ≤ 2^n) {a : ZMod p} (ha : InBox U n a) :
    1/2 ≤ (ft (kernel U n) a).re := by
  have small : eps (5*n) ≤ 1/8 :=
    (eps_antitone (by omega : 3 ≤ 5*n)).trans (by norm_num [eps])
  have hm : (𝔼 x, kernel U n x) = 1 := density_mean _ _
  have hh (x) : (3/4)*kernel U n x - 2*eps (5*n) ≤ kernel U n x * (chi a x).re := by
    have hpos : 0 < kernel U n x := density_pos _ _ _
    by_cases hx : Bohr U (eps (5*n)) x
    · have h := (Complex.abs_re_le_norm _).trans (chi_center_le a x)
      rw [Complex.sub_re,Complex.one_re] at h
      have hre : 3/4 ≤ (chi a x).re := by
        linarith only [(abs_le.mp h).1,box_shift hn hd ha hx]
      have he : 0 ≤ eps (5*n) := by unfold eps; positivity
      rw [mul_comm _ (chi a x).re]
      exact (sub_le_self _ (by positivity)).trans (mul_le_mul_of_nonneg_right hre hpos.le)
    · have h := (abs_le.mp ((Complex.abs_re_le_norm _).trans (norm_chi a x).le)).1
      linarith only [mul_le_mul_of_nonneg_left h hpos.le,kernel_off hn hd x hx,hpos]
  simp only [ft,Complex.re_expect,Complex.re_ofReal_mul]
  apply le_trans _ (expect_le_expect (s := univ) (fun x _ => hh x))
  rw [expect_sub_distrib,← mul_expect,hm,Fintype.expect_const]
  linarith

theorem good_kernel (hn : 2 ≤ n) (hd : d ≤ 2^n) (U : Fin d → ZMod p) :
    Kernel U n (25*n) (kernel U n) := by
  refine ⟨density_pos _ _,density_mean _ _,(density_good _ _).positive,?_,?_,?_,
    ratio hn hd,?_,fun _ ha => high_coefficient hn hd ha⟩
  · intro ξ hξ
    obtain ⟨c,hc,he⟩ := (density_good U (exponent n)).box ξ hξ
    exact ⟨c,fun i => (hc i).trans (side_bound hn hd),he⟩
  · refine expect_le univ_nonempty fun x _ => ?_
    split_ifs with hx
    · unfold eps; positivity
    · have hh : ¬Bohr U (eps (5*n)) x :=
        fun h => hx (h.mono (eps_antitone (by omega)))
      exact (kernel_off hn hd x hh).trans (eps_antitone (by omega))
  · intro r hr x y hy
    exact (log_control hn hd hr x y hy).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (by omega)) hr)
  · intro y hy
    apply (expect_le_expect (s := univ) (fun x _ => ratio hn hd x y hy)).trans
    rw [← mul_expect,kernel,density_mean,mul_one]

end ProductKernel

lemma Kernel.enlarge (h : Kernel U n L w) (hl : L ≤ m) : Kernel U n m w := by
  refine ⟨h.pos,h.mean,h.fourier,?_,h.leakage,?_,?_,?_,h.high⟩
  · intro ξ hξ
    obtain ⟨c,hc,he⟩ := h.support ξ hξ
    exact ⟨c,fun i => (hc i).trans (Nat.pow_le_pow_right (by decide) hl),he⟩
  · intro r hr x y hy
    exact (h.logLip hr x y hy).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hl) hr)
  · exact fun x y hy => h.small x y (hy.mono (ProductKernel.eps_antitone hl))
  · exact fun y hy => h.l1 y (hy.mono (ProductKernel.eps_antitone hl))

theorem kernels : Kernels :=
  ⟨25,by decide,fun hn hd U => ⟨_,ProductKernel.good_kernel hn hd U⟩⟩

#print Kernels
#print axioms ProductKernel.good_kernel
#print axioms kernels
end Cyclic.Orders.NearFour.Exact
end
