import SharpCoordDualFibre

/-! Parseval with normalized torus Haar on the base and counting on
the label coordinate, on both sides of the duality. -/
noncomputable section
namespace Cyclic.Sharp.Ext
open MeasureTheory UnitAddTorus Filter
open scoped Classical Matrix ComplexConjugate
set_option autoImplicit false
variable {m d : ℕ} {M : Matrix (Fin m) (Fin d) ℤ} {f : Ext M → ℂ}

theorem parseval_integrable (hf : Measurable f) (hi : Integrable f (μ M))
    (h2 : Integrable (fun x => ‖f x‖^2) (μ M)) :
    Integrable (fun ξ => ‖hat f ξ‖^2) (μ Mᵀ) ∧
      (∫ ξ, ‖hat f ξ‖^2 ∂μ Mᵀ) = ∫ x, ‖f x‖^2 ∂μ M := by
  obtain ⟨hI,hE⟩ := partialHat_square hf hi h2
  have hh : ∀ᵐ θ ∂haar m, HasSum (fun k : Z d => ‖hat f (mk Mᵀ θ k)‖^2)
      (∫ a, ‖partialHat f θ a‖^2 ∂haar d) := by
    filter_upwards [hI.prod_left_ae] with θ hθ
    have hm : Measurable (partialHat f θ) := (measurable_partialHat hf).comp
      (f := fun a => (a,θ)) (measurable_id.prodMk measurable_const)
    simp only [hat_mk hi]
    exact torus_parseval ((memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr hθ)
  have hk : ∀ᵐ θ ∂haar m, Integrable (fun k => ‖hat f (mk Mᵀ θ k)‖^2) Measure.count := by
    filter_upwards [hh] with θ hθ
    rw [integrable_count_iff]
    simp only [Real.norm_of_nonneg (sq_nonneg _)]
    exact hθ.summable
  have ht : Integrable (fun z : Torus m × Z d => ‖hat f (mk Mᵀ z.1 z.2)‖^2)
      ((haar m).prod Measure.count) := by
    apply (integrable_prod_iff ?_).mpr
    · refine ⟨hk,hI.integral_prod_right.congr ?_⟩
      filter_upwards [hh,hk] with θ hθ hθi
      simp only [Real.norm_of_nonneg (sq_nonneg _),integral_countable hθi]
      simpa [Measure.real_def] using hθ.tsum_eq.symm
    · exact ((measurable_hat hf).norm.pow_const 2).aestronglyMeasurable
  refine ⟨ht,?_⟩
  rw [integral_sum _ (show Integrable (fun ξ => ‖hat f ξ‖^2) (μ Mᵀ) from ht),← hE]
  exact integral_congr_ae (hh.mono fun _ h => h.tsum_eq)

theorem square_hat_integrable (hf : Measurable f) (hi : Integrable f (μ M))
    (h2 : Integrable (fun x => ‖f x‖^2) (μ M)) :
    Integrable (fun ξ => ‖hat f ξ‖^2) (μ Mᵀ) :=
  (parseval_integrable hf hi h2).1

theorem parseval (hf : Measurable f) (hi : Integrable f (μ M))
    (h2 : Integrable (fun x => ‖f x‖^2) (μ M)) :
    (∫ ξ, ‖hat f ξ‖^2 ∂μ Mᵀ) = ∫ x, ‖f x‖^2 ∂μ M :=
  (parseval_integrable hf hi h2).2

theorem hat_memLp (hf : Measurable f) (hi : Integrable f (μ M)) (h2 : MemLp f 2 (μ M)) :
    MemLp (hat f) 2 (μ Mᵀ) :=
  (memLp_two_iff_integrable_sq_norm (measurable_hat hf).aestronglyMeasurable).mpr
    (square_hat_integrable hf hi ((memLp_two_iff_integrable_sq_norm
      hf.aestronglyMeasurable).mp h2))

#print axioms parseval
#print axioms square_hat_integrable
#print axioms hat_memLp
end Cyclic.Sharp.Ext
