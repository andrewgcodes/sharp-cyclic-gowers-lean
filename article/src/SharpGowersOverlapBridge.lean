import SharpGowersOverlap

/-! Interchanging the compact parameter with the two possibly noncompact
shifts. The statement applies at each base point, including the identity. -/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal ComplexConjugate
namespace Cyclic.Sharp.Overlap
set_option autoImplicit false

variable {E : Type} [MeasurableSpace E] [AddCommGroup E] [MeasurableAdd₂ E]
variable {m : Measure E} {F : E → ℂ} {K : E → E → ℂ} {B : Set E}

variable {Y T : Type} [MeasurableSpace Y] [MeasurableSpace T]
  [AddCommGroup Y] [AddCommGroup T] [MeasurableAdd₂ Y] [MeasurableAdd₂ T]
  {μ : Measure Y} {ν : Measure T} [SFinite μ] [IsProbabilityMeasure ν]
  [μ.IsAddLeftInvariant] [ν.IsAddLeftInvariant]
  {f : Y × T → ℂ} {k : (Y × T) → (Y × T) → ℂ} {D : Set (Y × T)} {R ρ ε : ℝ}

local instance prod_measurableAdd : MeasurableAdd₂ (Y × T) :=
  ⟨(measurable_fst.fst.add measurable_snd.fst).prodMk
     (measurable_fst.snd.add measurable_snd.snd)⟩

theorem side_integrable (h : Dominated (μ.prod ν) f k) (y : Y) :
    Integrable (Function.uncurry fun t q => ‖S (μ.prod ν) k (y,t) q‖^2)
      (ν.prod ((μ.prod ν).prod (μ.prod ν))) := by
  have hm : Measurable (Function.uncurry fun t q => ‖S (μ.prod ν) k (y,t) q‖^2) :=
    (h.S_measurable.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)).norm.pow_const _
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  refine ⟨Eventually.of_forall fun t => h.S_sq_int (y,t),?_⟩
  have ht : StronglyMeasurable (fun t => ∫ q, ‖S (μ.prod ν) k (y,t) q‖^2
      ∂(μ.prod ν).prod (μ.prod ν)) := hm.stronglyMeasurable.integral_prod_right
  simp only [Function.uncurry,Real.norm_of_nonneg (sq_nonneg _)]
  apply Integrable.of_bound ht.aestronglyMeasurable 1
  refine Eventually.of_forall fun t => ?_
  rw [Real.norm_of_nonneg (integral_nonneg (fun _ => sq_nonneg _))]
  exact (h.S_slice _).trans (h.kernel_power _)

theorem side_fubini (h : Dominated (μ.prod ν) f k) (y : Y) :
    (∫ t, s (μ.prod ν) k (y,t)^2 ∂ν) =
    ∫ q, ∫ t, ‖S (μ.prod ν) k (y,t) q‖^2 ∂ν ∂(μ.prod ν).prod (μ.prod ν) := by
  simp only [s_square]
  exact integral_integral_swap (side_integrable h y)

theorem side_le (h : Dominated (μ.prod ν) f k) (y : Y)
    (hside : ∀ᵐ q ∂(μ.prod ν).prod (μ.prod ν),
      (∫ t, ‖S (μ.prod ν) k (y,t) q‖^2 ∂ν) ≤ ∫ t, ‖S (μ.prod ν) k (0,t) q‖^2 ∂ν) :
    (∫ t, s (μ.prod ν) k (y,t)^2 ∂ν) ≤ ∫ t, s (μ.prod ν) k (0,t)^2 ∂ν := by
  rw [side_fubini h y,side_fubini h 0]
  exact integral_mono_ae (side_integrable h y).integral_prod_right
    (side_integrable h 0).integral_prod_right hside

theorem restrict_pointwise (h : Dominated (μ.prod ν) f k)
    (hR : 0 < R) (hρ : 0 < ρ) (hε : 0 < ε)
    (hD : MeasurableSet D) (hfin : (μ.prod ν) D ≠ ⊤) (hsize : (μ.prod ν).real D ≤ R)
    (hfib : ∀ᵐ y ∂μ, Restriction.fibre ν D y = 0 ∨ ρ ≤ Restriction.fibre ν D y)
    (hc : ε ≤ ‖pairing (μ.prod ν) k D‖)
    (hside : ∀ᵐ y ∂μ, ∀ᵐ q ∂(μ.prod ν).prod (μ.prod ν),
      (∫ t, ‖S (μ.prod ν) k (y,t) q‖^2 ∂ν) ≤ ∫ t, ‖S (μ.prod ν) k (0,t) q‖^2 ∂ν) :
    ρ*ε^2/R^4 ≤ ∫ q, ∫ t, ‖S (μ.prod ν) k (0,t) q‖^2 ∂ν ∂(μ.prod ν).prod (μ.prod ν) := by
  rw [← side_fubini h 0]
  exact restrict h hR hρ hε hD hfin hsize hfib hc (hside.mono fun y hy => side_le h y hy)

#print axioms side_fubini
#print axioms restrict_pointwise
end Cyclic.Sharp.Overlap
