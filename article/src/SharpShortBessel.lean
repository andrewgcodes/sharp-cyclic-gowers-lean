import SharpShortDefs

/-! Parseval and stability of the mass on any finite set of frequencies.
The error bound has no dependence on the number of frequencies. -/

noncomputable section
namespace Cyclic.Sharp
open MeasureTheory UnitAddTorus Finset
open scoped ENNReal
set_option autoImplicit false
variable {d : ℕ}

theorem torus_parseval {f : Torus d → ℂ} (hf : MemLp f 2 (haar d)) :
    HasSum (fun m => ‖mFourierCoeff f m‖ ^ 2) (∫ x, ‖f x‖ ^ 2 ∂haar d) := by
  let F := hf.toLp f
  have he : (fun x => F x) =ᵐ[haar d] f := hf.coeFn_toLp
  have eq : (∫ x, ‖f x‖ ^ 2 ∂haar d) = ∫ x, ‖F x‖ ^ 2 ∂haar d := by
    apply integral_congr_ae
    filter_upwards [he] with x hx
    exact congrArg (fun z : ℂ => ‖z‖ ^ 2) hx.symm
  rw [eq]
  refine (hasSum_sq_mFourierCoeff F).congr_fun ?_
  intro m
  have hm : mFourierCoeff f m = mFourierCoeff F m := by
    rw [coeff_integral,coeff_integral]
    exact integral_congr_ae (Filter.EventuallyEq.mul Filter.EventuallyEq.rfl he.symm)
  rw [hm]

theorem torus_bessel {f : Torus d → ℂ} (hf : MemLp f 2 (haar d)) (S : Finset (Z d)) :
    mass (mFourierCoeff f) S ≤ ∫ x, ‖f x‖ ^ 2 ∂haar d := by
  have h := torus_parseval hf
  exact (h.summable.sum_le_tsum S (fun _ _ => sq_nonneg _)).trans_eq h.tsum_eq

theorem coeff_integrable {f : Torus d → ℂ} (hf : MemLp f 2 (haar d)) (m : Z d) :
    Integrable (fun x => mFourier m x * f x) (haar d) := by
  refine (hf.integrable (by norm_num)).bdd_mul (c := 1)
    (mFourier m).continuous.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun x => ((mFourier m).norm_coe_le_norm x).trans_eq mFourier_norm

theorem coeff_sub {f g : Torus d → ℂ} (hf : MemLp f 2 (haar d)) (hg : MemLp g 2 (haar d))
    (m : Z d) : mFourierCoeff (g-f) m = mFourierCoeff g m - mFourierCoeff f m := by
  simp only [coeff_integral,Pi.sub_apply,mul_sub]
  exact integral_sub (coeff_integrable hg _) (coeff_integrable hf _)

theorem torus_mass_le (f g : Torus d → ℂ) (hf : MemLp f 2 (haar d)) (hg : MemLp g 2 (haar d))
    (W : Finset (Z d)) :
    mass (mFourierCoeff g) W ≤ 2 * mass (mFourierCoeff f) W +
      2 * ∫ x, ‖g x - f x‖ ^ 2 ∂haar d := by
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (torus_bessel (hg.sub hf) W) (by norm_num)))
  simp only [mass,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [coeff_sub hf hg]
  have h := norm_sub_le_norm_sub_add_norm_sub (mFourierCoeff g i) (mFourierCoeff f i) 0
  simp only [sub_zero] at h
  have h' := pow_le_pow_left₀ (norm_nonneg _) h 2
  linarith only [h',sq_nonneg (‖mFourierCoeff g i - mFourierCoeff f i‖ - ‖mFourierCoeff f i‖)]

#print axioms torus_parseval
#print axioms torus_bessel
#print axioms torus_mass_le
end Cyclic.Sharp
end
