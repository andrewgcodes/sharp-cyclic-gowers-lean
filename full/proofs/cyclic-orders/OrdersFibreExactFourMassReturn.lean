import OrdersFibreExactFourMassReturnBox

/-! A second positive kernel reads a translated box through one
modulation. The pairing uses b(y-x) and the conjugate on the y input. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Finset Gowers
open Sharp (eps)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p d : ℕ}

variable [NeZero p] {q L M : ℕ} {U : Fin d → ZMod p} {w b : ZMod p → ℝ}
  {g : ZMod p → ℂ} {η : ℝ}

namespace MassReturn

lemma convolution (b : ZMod p → ℝ) (F : ZMod p → ℂ) :
    (𝔼 x, F x * (𝔼 y, (b (y-x):ℂ) * conj (F y))).re =
      (𝔼 z, (b z:ℂ) * autocorr F z).re := by
  rw [← Complex.conj_re (𝔼 x, F x * (𝔼 y, (b (y-x):ℂ) * conj (F y)))]
  simp only [conj_expect,map_mul,starRingEnd_self_apply,Complex.conj_ofReal,
    autocorr,mul_expect]
  conv_rhs => rw [expect_comm]
  refine congrArg Complex.re (expect_congr rfl fun x _ => ?_)
  refine Fintype.expect_equiv (Equiv.addLeft x).symm _ _ fun y => ?_
  change conj (F x) * ((b (y-x) : ℂ) * F y) =
    (b (-x+y) : ℂ) * (conj (F x) * F (x+(-x+y)))
  rw [add_neg_cancel_left,neg_add_eq_sub]
  ring

lemma modulated (g : ZMod p → ℂ) (κ z : ZMod p) :
    autocorr (fun x => g x * conj (chi κ x)) z = autocorr g z * conj (chi κ z) := by
  rw [autocorr,autocorr,expect_mul]
  refine expect_congr rfl fun x _ => ?_
  have he : chi κ x * conj (chi κ x) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_chi,one_pow,Complex.ofReal_one]
  simp only [chi_add,map_mul,starRingEnd_self_apply]
  linear_combination (conj (g x) * g (x+z) * conj (chi κ z)) * he

lemma pairing (g : ZMod p → ℂ) (b : ZMod p → ℝ) (κ : ZMod p) :
    (𝔼 x, g x * conj (chi κ x) * (𝔼 y, (b (y-x):ℂ) * conj (g y * conj (chi κ y)))).re =
    ∑ j, ‖hat g j‖^2 * (transform b (j-κ)).re := by
  rw [convolution b (fun x => g x * conj (chi κ x))]
  simp only [modulated]
  simp only [autocorr_expansion,sum_mul,mul_sum,expect_sum_comm,Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← Complex.re_ofReal_mul,transform,mul_expect]
  refine congrArg Complex.re (expect_congr rfl fun z _ => ?_)
  rw [sub_eq_add_neg j κ,Spectral.chi_plus,chi_neg_left]
  ring

lemma pairing_lower (hb : Kernel U L M b) (g : ZMod p → ℂ) (κ : ZMod p) :
    (∑ j with InBox U L (j-κ), ‖hat g j‖^2) / 2 ≤
    (𝔼 x, g x * conj (chi κ x) * (𝔼 y, (b (y-x):ℂ) * conj (g y * conj (chi κ y)))).re := by
  rw [pairing,div_eq_mul_one_div,sum_mul]
  apply le_trans (sum_le_sum (fun j hj => mul_le_mul_of_nonneg_left
    (hb.high (j-κ) (mem_filter.mp hj).2) (sq_nonneg ‖hat g j‖)))
  apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
  intro j _ _
  obtain ⟨a,ha,he⟩ := hb.fourier (j-κ)
  rw [he,Complex.ofReal_re]
  exact mul_nonneg (sq_nonneg _) ha

end MassReturn

theorem mass_return (hg : Bdd g) (hw : Kernel U q L w) (hb : Kernel U L M b)
    (α : ZMod p) (hη : 0 < η) (h : η ≤ 𝔼 z, w z * ‖hat (delta z g) α‖^2) :
    ∃ κ : ZMod p, η^2/2 ≤
      (𝔼 x, g x * conj (chi κ x) * (𝔼 y, (b (y-x):ℂ) * conj (g y * conj (chi κ y)))).re := by
  obtain ⟨κ,hκ⟩ := translated_mass hg hw α hη h
  exact ⟨κ,(div_le_div_of_nonneg_right hκ (by norm_num)).trans (MassReturn.pairing_lower hb g κ)⟩

#check @mass_return
#print axioms MassReturn.pairing
#print axioms mass_return
end Cyclic.Orders.NearFour.Exact
end
