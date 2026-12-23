import SharpPartnersMeasureDefs
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.WithDensity

/-! Matrix coefficients with a subprobability law. Only weak measurability is
needed in the Hilbert space. We construct the weak mean by Riesz duality,
so no separability or joint measurability of the vector family is required. -/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal ComplexConjugate InnerProductSpace
namespace Cyclic.Sharp.MatrixCoeff
open Euclid
set_option autoImplicit false

variable {X E : Type} [MeasurableSpace X]
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

variable {μ : Measure X} [IsFiniteMeasure μ]

theorem norm_mean_sq (hm : μ Set.univ ≤ 1) {f : X → ℂ} (hf : Integrable f μ)
    {g : X → ℝ} (hg : Integrable g μ) (h : ∀ x, ‖f x‖^2 ≤ g x) :
    ‖∫ x, f x ∂μ‖^2 ≤ ∫ x, g x ∂μ := by
  let a := ‖∫ x, f x ∂μ‖
  have ha : 0 ≤ a := norm_nonneg _
  have h1 : μ.real Set.univ ≤ 1 := by
    simpa only [Measure.real_def,ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top hm
  have h2 : (∫ x, 2*a*‖f x‖ ∂μ) ≤ ∫ x, (g x + a^2) ∂μ := by
    refine integral_mono (hf.norm.const_mul _) (hg.add (integrable_const _)) fun x => ?_
    nlinarith only [h x,sq_nonneg (‖f x‖ - a)]
  rw [integral_const_mul, integral_add hg (integrable_const _), integral_const,
    smul_eq_mul] at h2
  have h3 : a ≤ ∫ x, ‖f x‖ ∂μ := norm_integral_le_integral_norm f
  change a^2 ≤ _
  nlinarith only [h2,mul_le_of_le_one_left (sq_nonneg a) h1,
    mul_le_mul_of_nonneg_left h3 ha]

omit [CompleteSpace E] in
theorem scalar_integrable {v : X → E}
    (hv : ∀ y, Measurable fun s => ⟪v s,y⟫_ℂ) (hb : ∀ s, ‖v s‖ ≤ 1) (y : E) :
    Integrable (fun s => ⟪v s,y⟫_ℂ) μ := by
  refine Integrable.of_bound (hv y).aestronglyMeasurable ‖y‖
    (Eventually.of_forall fun s => ?_)
  exact (norm_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hb _))

theorem weak_mean (μ : Measure X) [IsFiniteMeasure μ] {v : X → E}
    (hv : ∀ y, Measurable fun s => ⟪v s,y⟫_ℂ) (hb : ∀ s, ‖v s‖ ≤ 1) :
    ∃ V : E, ∀ y : E, ⟪V,y⟫_ℂ = ∫ s, ⟪v s,y⟫_ℂ ∂μ := by
  let L : E →ₗ[ℂ] ℂ :=
    { toFun := fun y => ∫ s, ⟪v s,y⟫_ℂ ∂μ
      map_add' := fun x y => by
        simp only [inner_add_right]
        exact integral_add (scalar_integrable hv hb x) (scalar_integrable hv hb y)
      map_smul' := fun a x => by
        simp only [inner_smul_right, integral_const_mul, RingHom.id_apply,smul_eq_mul] }
  have hL (y : E) : ‖L y‖ ≤ μ.real Set.univ * ‖y‖ := by
    apply le_trans (norm_integral_le_integral_norm _)
    rw [← smul_eq_mul,← integral_const]
    apply integral_mono (scalar_integrable hv hb y).norm (integrable_const _)
    exact fun s => (norm_inner_le_norm _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (hb s))
  let T : StrongDual ℂ E := L.mkContinuous _ hL
  exact ⟨(InnerProductSpace.toDual ℂ E).symm T,fun _ => InnerProductSpace.toDual_symm_apply⟩

theorem gram (hm : μ Set.univ ≤ 1) (v : X → E)
    (hv : ∀ y, Measurable fun s => ⟪v s,y⟫_ℂ) (hb : ∀ s, ‖v s‖ ≤ 1)
    (u : E) (hu : ‖u‖ ≤ 1) (g : X → X → ℝ)
    (hg : Integrable (Function.uncurry g) (μ.prod μ))
    (hg' : ∀ s, Integrable (g s) μ)
    (h : ∀ s t, ‖⟪v t,v s⟫_ℂ‖^2 ≤ g s t) :
    ‖∫ s, ⟪v s,u⟫_ℂ ∂μ‖^4 ≤ ∫ s, ∫ t, g s t ∂μ ∂μ := by
  obtain ⟨V,hV⟩ := weak_mean μ hv hb
  rw [← hV u, show (4:ℕ) = 2*2 by decide, pow_mul]
  have h0 : ‖⟪V,u⟫_ℂ‖^2 ≤ ‖⟪V,V⟫_ℂ‖ := by
    rw [inner_self_eq_norm_sq_to_K,norm_pow]
    rw [RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_inner_le_norm _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) hu)) _
  apply le_trans (pow_le_pow_left₀ (sq_nonneg _) h0 2)
  rw [hV V]
  apply norm_mean_sq hm (scalar_integrable hv hb _) hg.integral_prod_left
  intro s
  rw [← inner_conj_symm,Complex.norm_conj,hV]
  exact norm_mean_sq hm (scalar_integrable hv hb _) (hg' s) (h s)

#print axioms gram


section
variable [AddCommGroup X] [MeasurableSub₂ X]

theorem matrix (hm : μ Set.univ ≤ 1) {w : X → ℝ} (hw : Measurable w)
    (h0 : ∀ x, 0 ≤ w x) (h1 : ∀ x, w x ≤ 1)
    {u : X → E} (hu : ∀ y, Measurable fun s => ⟪u s,y⟫_ℂ)
    (hb : ∀ x, ‖u x‖ ≤ 1) (he : ∀ x y, ‖⟪u x,u y⟫_ℂ‖^2 = w (x-y)) :
    (∫ s, w s ∂μ)^4 ≤ ∫ s, ∫ t, w (t-s) ∂μ ∂μ := by
  let v := fun s => ⟪u s,u 0⟫_ℂ • u s
  have hv (y : E) : Measurable fun s => ⟪v s,y⟫_ℂ := by
    simp only [v,inner_smul_left]
    exact (continuous_star.measurable.comp (hu _)).mul (hu _)
  have hu1 (s) : ‖⟪u s,u 0⟫_ℂ‖ ≤ 1 :=
    (norm_inner_le_norm _ _).trans (mul_le_one₀ (hb _) (norm_nonneg _) (hb _))
  have hv1 (s) : ‖v s‖ ≤ 1 := by
    rw [show v s = _ from rfl, norm_smul]
    exact mul_le_one₀ (hu1 _) (norm_nonneg _) (hb _)
  have ht (s) : ⟪v s,u 0⟫_ℂ = (w s : ℂ) := by
    have h := he s 0
    rw [sub_zero] at h
    rw [show v s = _ from rfl,inner_smul_left,Complex.conj_mul',← Complex.ofReal_pow,h]
  have hd (s t) : ‖⟪v t,v s⟫_ℂ‖^2 ≤ w (t-s) := by
    unfold v
    rw [← he t s,inner_smul_left, inner_smul_right, norm_mul, norm_mul, Complex.norm_conj]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    apply le_trans (mul_le_of_le_one_left (by positivity) (hu1 t))
    exact mul_le_of_le_one_left (norm_nonneg _) (hu1 s)
  have hg : Integrable (Function.uncurry (fun s t => w (t-s))) (μ.prod μ) := by
    refine Integrable.of_bound (hw.comp (measurable_snd.sub measurable_fst)).aestronglyMeasurable 1
      (Eventually.of_forall fun x => ?_)
    change ‖w (x.2-x.1)‖ ≤ 1
    rw [Real.norm_eq_abs,abs_of_nonneg (h0 _)]
    exact h1 _
  have hg' (s : X) : Integrable (fun t => w (t-s)) μ := by
    refine Integrable.of_bound (hw.comp (measurable_id.sub measurable_const)).aestronglyMeasurable 1
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (h0 _)]
    exact h1 _
  have h := gram hm v hv hv1 (u 0) (hb _) (fun s t => w (t-s)) hg hg' hd
  simpa only [ht,integral_complex_ofReal,Complex.norm_real,Real.norm_of_nonneg
    (integral_nonneg (μ := μ) h0)] using h

end
#print axioms matrix
end Cyclic.Sharp.MatrixCoeff
