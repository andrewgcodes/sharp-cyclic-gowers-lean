import SharpPartnersConcentrationConditional

noncomputable section
open MeasureTheory Filter Topology Finset
open scoped Classical ENNReal
namespace Cyclic.Sharp.Star
open Euclid (Four Three Coupling omit1 omit2 omit3 omit4)
set_option autoImplicit false
variable {G H X : Type} [AddCommGroup G] [MeasurableSpace G]
  [AddCommGroup H] [MeasurableSpace H] [AddCommGroup X] [MeasurableSpace X]
  {m : Measure G} {τ : Measure H} {ρ : Measure X} [SFinite m] [SFinite τ]
  {T : Param X → ℂ} {f : X → ℂ} {e : G × H ≃+ X} {S : Set G}

omit [AddCommGroup X] [MeasurableSpace X] in
lemma power_indicator (S : Set X) (f : X → ℂ) :
    power (S.indicator f) = S.indicator (power f) := by
  ext x
  by_cases hx : x ∈ S
  · simp [hx,power]
  · simp [hx,power,Real.zero_rpow (by norm_num : (16/5:ℝ) ≠ 0)]

omit [MeasurableSpace G] [MeasurableSpace X] [SFinite τ] in
lemma fibre_restrict (e : G × H ≃+ X) (τ : Measure H) (f : X → ℂ) (S : Set G) :
    fibrePower τ e ((project e ⁻¹' S).indicator f) = S.indicator (fibrePower τ e f) := by
  funext x
  unfold fibrePower
  rw [power_indicator]
  by_cases hx : x ∈ S <;> simp [Set.indicator,project,hx]

omit [AddCommGroup X] [MeasurableSpace G] [MeasurableSpace H] in
lemma full_masked (hf : Measurable f) : Reflect.Masked (power f) (Reflect.same f) := by
  refine ⟨fun _ => hf,fun i x => ?_⟩
  rw [power,← Real.rpow_mul (norm_nonneg _),show (16/5:ℝ)*(5/16) = 1 by norm_num,
    Real.rpow_one]
  exact le_rfl

variable [MeasurableAdd₂ X] [MeasurableNeg X] [SFinite ρ] [ρ.IsAddLeftInvariant]

omit [MeasurableNeg X] [SFinite ρ] [ρ.IsAddLeftInvariant] in
lemma conditional_measurable (he : MeasurePreserving e (m.prod τ) ρ) (hf : Measurable f)
    (hT : Reflect.Phase T) : Measurable (conditional τ e T f) := by
  apply StronglyMeasurable.measurable
  exact StronglyMeasurable.integral_prod_right (f := fun x z =>
    Reflect.integrand T (Reflect.same f) (zip e (x,z)))
    ((Reflect.integrand_measurable hT (full_masked hf)).comp (zip_law he).measurable).stronglyMeasurable

lemma conditional_mean (he : MeasurePreserving e (m.prod τ) ρ)
    (hf : Measurable f) (hp : Base ρ (power f)) (hT : Reflect.Phase T) :
    (∫ x, conditional τ e T f x ∂law m) = Reflect.mixed ρ T (Reflect.same f) :=
  (zip_integral he (Reflect.integrand_integrable hT hp (full_masked hf))).symm

lemma signed_fibre (he : MeasurePreserving e (m.prod τ) ρ) (he' : Measurable e.symm)
    (hf : Measurable f) (hp : Base ρ (power f)) (hT : Reflect.Phase T)
    (hS : MeasurableSet S) :
    signed m (conditional τ e T f) S =
      (Reflect.mixed ρ T (Reflect.atBase f (project e ⁻¹' S))).re := by
  have hs : MeasurableSet (project e ⁻¹' S) := (measurable_fst.comp he') hS
  have h := Reflect.integrand_integrable hT hp (Reflect.base_mask hs hf)
  rw [signed,← integral_indicator (measurable_fst hS),Reflect.mixed,zip_integral he h]
  apply congrArg Complex.re
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  rw [Reflect.base_identity]
  have h₁ (z : Param H) : (zip e (x,z)).1 = e (x.1,z.1) := rfl
  by_cases hx : x.1 ∈ S <;> simp [Set.indicator,h₁,project,hx,conditional]

#print axioms conditional_mean
#print axioms signed_fibre

end Cyclic.Sharp.Star
end
