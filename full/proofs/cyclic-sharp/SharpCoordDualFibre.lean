import SharpCoordDualSeries

/-! In the cell chart, the transform is a discrete Fourier series,
a unit phase correction, and the usual torus Fourier coefficient. -/
noncomputable section
namespace Cyclic.Sharp.Ext
open MeasureTheory UnitAddTorus Filter
open scoped Classical Matrix ComplexConjugate
set_option autoImplicit false
variable {m d : ℕ} {M : Matrix (Fin m) (Fin d) ℤ} {f : Ext M → ℂ}

theorem char_mk (M : Matrix (Fin m) (Fin d) ℤ) (θ : Torus m) (k : Z d) (a : Torus d) (l : Z m) :
    char (mk Mᵀ θ k) (mk M a l) =
      char (mk Mᵀ θ 0) (mk M a 0) * mFourier l θ * mFourier k a := by
  have h : mk Mᵀ θ k = mk Mᵀ θ 0 + mk Mᵀ 0 k := by apply ext <;> simp
  have e : mk M a l = mk M a 0 + mk M 0 l := by apply ext <;> simp
  rw [h,char_add_left,char_dual_zero,e,char_add,char_base_zero]

def partialHat (f : Ext M → ℂ) (θ : Torus m) (a : Torus d) : ℂ :=
  conj (char (mk Mᵀ θ 0) (mk M a 0)) * series (fun l => f (mk M a l)) θ

lemma norm_partialHat (f : Ext M → ℂ) (θ : Torus m) (a : Torus d) :
    ‖partialHat f θ a‖ = ‖series (fun l => f (mk M a l)) θ‖ := by
  simp only [partialHat,norm_mul,Complex.norm_conj,norm_char,one_mul]

lemma measurable_partialHat (hf : Measurable f) :
    Measurable (fun z : Torus d × Torus m => partialHat f z.2 z.1) := by
  have hc : Measurable (fun z : Torus d × Torus m => char (mk Mᵀ z.2 0) (mk M z.1 0)) :=
    (measurable_char M).comp (f := fun z : Torus d × Torus m => (mk Mᵀ z.2 0, mk M z.1 0))
      ((mk_meas measurable_snd measurable_const).prodMk (mk_meas measurable_fst measurable_const))
  have hs : Measurable (fun z : (Torus d × Torus m) × Z m =>
      f (mk M z.1.1 z.2) * conj (mFourier z.2 z.1.2)) := by
    apply measurable_from_prod_countable_left
    intro l
    exact (hf.comp (f := fun z : Torus d × Torus m => mk M z.1 l)
      (mk_meas measurable_fst measurable_const)).mul (Complex.continuous_conj.measurable.comp
        ((mFourier l).continuous.measurable.comp measurable_snd))
  exact (Complex.continuous_conj.measurable.comp hc).mul
    hs.stronglyMeasurable.integral_prod_right.measurable

lemma hat_mk (hi : Integrable f (μ M)) (θ : Torus m) (k : Z d) :
    hat f (mk Mᵀ θ k) = mFourierCoeff (partialHat f θ) k := by
  rw [hat,integral_mk _ (hat_integrable hi _),coeff_integral]
  apply integral_congr_ae
  refine Eventually.of_forall fun a => ?_
  dsimp only
  rw [partialHat,series,← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun l => ?_
  simp only [char_mk M θ k a l,map_mul,mFourier_neg]
  ring

lemma partialHat_square (hf : Measurable f) (hi : Integrable f (μ M))
    (h2 : Integrable (fun x => ‖f x‖^2) (μ M)) :
    Integrable (fun z : Torus d × Torus m => ‖partialHat f z.2 z.1‖^2)
      ((haar d).prod (haar m)) ∧
    (∫ θ, ∫ a, ‖partialHat f θ a‖^2 ∂haar d ∂haar m) = ∫ x, ‖f x‖^2 ∂μ M := by
  have h1 : Integrable (fun z : Torus d × Z m => f (mk M z.1 z.2))
      ((haar d).prod Measure.count) := hi
  have hs : Integrable (fun z : Torus d × Z m => ‖f (mk M z.1 z.2)‖^2)
      ((haar d).prod Measure.count) := h2
  have he : ∀ᵐ a ∂haar d, (∫ θ, ‖partialHat f θ a‖^2 ∂haar m) =
      ∫ l, ‖f (mk M a l)‖^2 ∂Measure.count := by
    filter_upwards [h1.prod_right_ae,hs.prod_right_ae] with a ha hb
    simp only [norm_partialHat]
    exact series_parseval ha hb
  have hI : Integrable (fun z : Torus d × Torus m => ‖partialHat f z.2 z.1‖^2)
      ((haar d).prod (haar m)) := by
    apply (integrable_prod_iff ?_).mpr
    · constructor
      · refine Eventually.of_forall fun a => ?_
        simp only [norm_partialHat]
        exact (memLp_two_iff_integrable_sq_norm (measurable_series _).aestronglyMeasurable).mp
          (series_memLp _)
      · apply hs.integral_prod_left.congr
        filter_upwards [he] with a ha
        simp only [Real.norm_of_nonneg (sq_nonneg _)]
        exact ha.symm
    · exact ((measurable_partialHat hf).norm.pow_const 2).aestronglyMeasurable
  refine ⟨hI,?_⟩
  exact (integral_prod_symm _ hI).symm.trans ((integral_prod _ hI).trans
    ((integral_congr_ae he).trans (integral_mk _ h2).symm))

#print axioms char_mk
#print axioms hat_mk
#print axioms partialHat_square
end Cyclic.Sharp.Ext
