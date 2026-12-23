import OrdersCoefficientsExactFourRows

/-! A large weighted derivative coefficient yields a translate of the
Fourier support box with large squared mass. The expansion uses the
conjugate of the derivative coefficient in the Gowers.delta convention. -/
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

def coeff (g : ZMod p → ℂ) (α j : ZMod p) :=
  conj (hat g (j+α)) * hat g j

def transform (w : ZMod p → ℝ) (j : ZMod p) := 𝔼 z, (w z:ℂ) * chi j z

lemma expansion (g : ZMod p → ℂ) (α z : ZMod p) :
    conj (hat (delta z g) α) = ∑ j, coeff g α j * chi j z := by
  simpa only [Spectral.derivative_hat,coeff] using
    (inversion (fun z => conj (hat (delta z g) α)) z).symm

lemma mass_expansion (g : ZMod p → ℂ) (α z : ZMod p) :
    (↑(‖hat (delta z g) α‖^2):ℂ) =
      ∑ k, ∑ j, (coeff g α j * conj (coeff g α k)) * chi (j-k) z := by
  rw [← Complex.norm_conj,Fourier.norm_square,expansion,map_sum,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun j _ => ?_
  have he : chi (j-k) z = chi j z * conj (chi k z) := by
    rw [sub_eq_add_neg,Spectral.chi_plus,chi_neg_left]
  rw [he,map_mul]
  ring

lemma weighted_mean (g : ZMod p → ℂ) (α : ZMod p) (w : ZMod p → ℝ) :
    (↑(𝔼 z, w z * ‖hat (delta z g) α‖^2) : ℂ) =
      ∑ k, ∑ j, (coeff g α j * conj (coeff g α k)) * transform w (j-k) := by
  rw [Complex.ofReal_expect]
  simp only [Complex.ofReal_mul,mass_expansion,mul_sum,expect_sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => ?_
  rw [transform,mul_expect]
  exact expect_congr rfl fun z _ => mul_left_comm _ _ _

lemma transform_bound (hw : Kernel U q L w) (j : ZMod p) : ‖transform w j‖ ≤ 1 := by
  apply (RCLike.norm_expect_le (K := ℂ)).trans
  apply le_trans _ hw.mean.le
  exact expect_le_expect fun z _ => by
    rw [norm_mul,norm_chi,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hw.pos _)]

lemma bound (hw : Kernel U q L w) (α : ZMod p) (g : ZMod p → ℂ) :
    (𝔼 z, w z * ‖hat (delta z g) α‖^2) ≤
      ∑ k, ‖coeff g α k‖ * ∑ j with InBox U L (j-k), ‖coeff g α j‖ := by
  apply (le_abs_self _).trans
  rw [← Real.norm_eq_abs,← Complex.norm_real,weighted_mean]
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun k _ => ?_
  apply (norm_sum_le _ _).trans
  rw [sum_filter,mul_sum]
  refine sum_le_sum fun j _ => ?_
  by_cases hj : InBox U L (j-k)
  · rw [if_pos hj,norm_mul,norm_mul,Complex.norm_conj,mul_comm ‖coeff g α j‖]
    exact mul_le_of_le_one_right (by positivity) (transform_bound hw _)
  · have he : transform w (j-k) = 0 := by_contra fun h => hj (hw.support _ h)
    rw [he,mul_zero,norm_zero,if_neg hj,mul_zero]

lemma local_cs (hg : Bdd g) (α : ZMod p) (D : Finset (ZMod p)) :
    (∑ j ∈ D, ‖coeff g α j‖)^2 ≤ ∑ j ∈ D, ‖hat g j‖^2 := by
  have hh := spectrum_mass hg
  rw [← Equiv.sum_comp (Equiv.addRight α)] at hh
  have h₁ : (∑ j ∈ D, ‖hat g (j+α)‖^2) ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ D)
      (fun j _ _ => sq_nonneg ‖hat g (j+α)‖)).trans hh
  simp only [coeff,norm_mul,Complex.norm_conj]
  exact (sum_mul_sq_le_sq_mul_sq D (fun j => ‖hat g (j+α)‖) (fun j => ‖hat g j‖)).trans
    (mul_le_of_le_one_left (sum_nonneg fun _ _ => sq_nonneg _) h₁)

lemma total (hg : Bdd g) (α : ZMod p) : (∑ k, ‖coeff g α k‖) ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [one_pow]
  exact (local_cs hg α univ).trans (spectrum_mass hg)

end MassReturn

open MassReturn in
theorem translated_mass (hg : Bdd g) (hw : Kernel U q L w) (α : ZMod p)
    (hη : 0 < η) (h : η ≤ 𝔼 z, w z * ‖hat (delta z g) α‖^2) :
    ∃ κ : ZMod p, η^2 ≤ ∑ j with InBox U L (j-κ), ‖hat g j‖^2 := by
  let c := fun k => ∑ j with InBox U L (j-k), ‖coeff g α j‖
  obtain ⟨κ,_,hκ⟩ := exists_max_image univ c univ_nonempty
  have h₀ : 0 ≤ c κ := sum_nonneg fun _ _ => norm_nonneg _
  have he : η ≤ c κ := by
    apply (h.trans (bound hw α g)).trans
    apply le_trans _ (mul_le_of_le_one_left h₀ (total hg α))
    rw [sum_mul]
    exact sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hκ k hk) (norm_nonneg _)
  exact ⟨κ,(pow_le_pow_left₀ hη.le he 2).trans (local_cs hg α _)⟩

#check @translated_mass
#print axioms translated_mass
end Cyclic.Orders.NearFour.Exact
end
