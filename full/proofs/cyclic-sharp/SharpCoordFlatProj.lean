import SharpCoordFlatChar

/-! Projection in physical coordinates is exact Fourier restriction.
All changes in the order of integration use the L¹ hypothesis. -/
noncomputable section
namespace Cyclic.Sharp.Flat
open MeasureTheory Filter UnitAddTorus
open scoped Classical Matrix ComplexConjugate
set_option autoImplicit false
variable {d m s r : ℕ} {M : Matrix (Fin m) (Fin d) ℤ}
  (i : Primitive d s) (j : Primitive s r) {f : Ext M → ℂ}

lemma proj_joint_measurable (hf : Measurable f) :
    Measurable (fun p : Ext M × Torus r => f (p.1 + J M i j p.2)) :=
  hf.comp (measurable_fst.add ((J_measurable i j M).comp measurable_snd))

lemma proj_measurable (hf : Measurable f) : Measurable (proj i j f) :=
  (proj_joint_measurable i j hf).stronglyMeasurable.integral_prod_right.measurable

lemma proj_bound (hb : ∀ x, ‖f x‖ ≤ 1) (x : Ext M) : ‖proj i j f x‖ ≤ 1 := by
  apply le_trans (norm_integral_le_of_norm_le_const (C := 1) ?_)
  · simp
  exact Eventually.of_forall fun w => hb _

lemma proj_joint_integrable (hf : Measurable f) (hint : Integrable f (Ext.μ M)) :
    Integrable (fun p : Ext M × Torus r => f (p.1 + J M i j p.2)) ((Ext.μ M).prod (haar r)) := by
  rw [integrable_prod_iff' (proj_joint_measurable i j hf).aestronglyMeasurable]
  refine ⟨Eventually.of_forall fun w => hint.comp_add_right (J M i j w),?_⟩
  simp only [integral_add_right_eq_self (fun x => ‖f x‖)]
  exact integrable_const _

lemma proj_integrable (hf : Measurable f) (hint : Integrable f (Ext.μ M)) :
    Integrable (proj i j f) (Ext.μ M) :=
  (proj_joint_integrable i j hf hint).integral_prod_left

lemma proj_mass (hf : Measurable f) (hint : Integrable f (Ext.μ M)) :
    (∫ x, ‖proj i j f x‖ ∂Ext.μ M) ≤ ∫ x, ‖f x‖ ∂Ext.μ M := by
  have h := (proj_joint_integrable i j hf hint).norm
  apply (integral_mono (proj_integrable i j hf hint).norm h.integral_prod_left
    (fun _ => norm_integral_le_integral_norm _)).trans_eq
  rw [← integral_prod _ h,integral_prod_symm _ h]
  simp only [integral_add_right_eq_self (fun x => ‖f x‖)]
  simp

lemma hat_shift (f : Ext M → ℂ) (ξ : Ext.Dual M) (y : Ext M) :
    (∫ x, f (x+y) * conj (Ext.char ξ x) ∂Ext.μ M) = Ext.char ξ y * Ext.hat f ξ := by
  rw [Ext.hat,← integral_add_right_eq_self (μ := Ext.μ M) (fun x => f x * conj (Ext.char ξ x)) y,
    ← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  dsimp only
  rw [Ext.shift_char ξ y x,add_comm y x]
  ring

variable (hi : ∀ n, M *ᵥ i.iz n = 0)
include hi

theorem hat_proj (hf : Measurable f) (hint : Integrable f (Ext.μ M)) (ξ : Ext.Dual M) :
    Ext.hat (proj i j f) ξ =
      if j.dual (i.dual ξ.label) = 0 then Ext.hat f ξ else 0 := by
  have h : Integrable (Function.uncurry
      (fun x w => f (x + J M i j w) * conj (Ext.char ξ x))) ((Ext.μ M).prod (haar r)) := by
    apply (proj_joint_integrable i j hf hint).mul_bdd (c := 1)
      (Complex.continuous_conj.measurable.comp ((Ext.measurable_char_apply ξ).comp
        measurable_fst)).aestronglyMeasurable
    exact Eventually.of_forall fun z => by simp
  rw [Ext.hat]
  simp only [proj,← integral_mul_const]
  rw [integral_integral_swap h]
  simp only [hat_shift,integral_mul_const,integral_char_J i j hi]
  split <;> simp

theorem square_proj (hf : Measurable f) (hint : Integrable f (Ext.μ M)) (hb : ∀ x, ‖f x‖ ≤ 1) :
    square (proj i j f) = ↑(band i j f) := by
  rw [square,Ext.fourth_prod (proj_measurable i j hf) (proj_integrable i j hf hint)
    (proj_bound i j hb),band,← integral_indicator (measurable_band_set i j M)]
  congr 1
  apply integral_congr_ae
  refine Eventually.of_forall fun ξ => ?_
  by_cases h : j.dual (i.dual ξ.label) = 0 <;> simp [hat_proj i j hi hf hint,Set.indicator,h]

#print axioms proj_integrable
#print axioms proj_mass
#print axioms hat_proj
#print axioms square_proj
end Cyclic.Sharp.Flat
