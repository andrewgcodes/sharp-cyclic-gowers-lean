import SharpDescentFibreMoment

/-! Joint absolute integrability and bounds on the selected fourth-moment
density, on the full product with the dual extension. -/
noncomputable section
namespace Cyclic.Sharp.Fibre
open MeasureTheory UnitAddTorus
open scoped Classical Matrix ComplexConjugate
set_option autoImplicit false

variable {d m t s : ℕ} {M : Mat d m} {H : Torus t → Ext M → ℂ}
    {j : Torus s →+ Torus t}

def density (M : Mat d m) (H : Torus t → Ext M → ℂ) (j : Torus s →+ Torus t)
    (p : Torus s × Ext.Dual M) := ‖Ext.hat (H (j p.1)) p.2‖^4

namespace Data
variable (h : Data H)
include h

lemma hat_eval {X : Type} [MeasurableSpace X] {z : X → Torus t} {ξ : X → Ext.Dual M}
    (hz : Measurable z) (hξ : Measurable ξ) :
    Measurable (fun u => Ext.hat (H (z u)) (ξ u)) := by
  let g := fun p : X × Ext M => H (z p.1) p.2 * conj (Ext.char (ξ p.1) p.2)
  have hp : Measurable (fun p : X × Ext M => (ξ p.1,p.2)) :=
    (hξ.comp measurable_fst).prodMk measurable_snd
  have hc := (Ext.measurable_char M).comp hp
  have hx : Measurable (fun p : X × Ext M => z p.1) := hz.comp measurable_fst
  have hm : Measurable g := (h.eval hx measurable_snd).mul
    (Complex.continuous_conj.measurable.comp hc)
  have hr := (hm.stronglyMeasurable.integral_prod_right' (ν := Ext.μ M)).measurable
  simpa only [g,Ext.hat] using hr

theorem hat_measurable (hj : Measurable j) :
    Measurable (fun p : Torus s × Ext.Dual M => Ext.hat (H (j p.1)) p.2) :=
  h.hat_eval (X := Torus s × Ext.Dual M) (z := fun p => j p.1) (ξ := Prod.snd)
    (hj.comp measurable_fst) measurable_snd

theorem hat_unit (z : Torus t) (ξ : Ext.Dual M) : ‖Ext.hat (H z) ξ‖ ≤ 1 :=
  (Ext.norm_hat_le _ _).trans (h.norm_integral z)

lemma fourth_le (z : Torus t) :
    (∫ ξ, ‖Ext.hat (H z) ξ‖^4 ∂Ext.μ Mᵀ) ≤ 1 := by
  have he := (norm_integral_le_integral_norm (μ := (Ext.μ M).prod (Ext.μ M)) (S M H z)).trans
    (h.row_norm z)
  rw [h.row_eq,Complex.norm_real,Real.norm_of_nonneg
    (integral_nonneg (fun _ => by positivity))] at he
  exact he

theorem density_integrable (hj : Measurable j) :
    Integrable (density M H j) ((haar s).prod (Ext.μ Mᵀ)) := by
  have hm : Measurable (density M H j) := by
    unfold density
    exact (h.hat_measurable hj).norm.pow_const 4
  have hi (z : Torus s) : Integrable (fun ξ => density M H j (z,ξ)) (Ext.μ Mᵀ) := by
    have hx := Ext.hat_fourth_integrable (M := M) (f := H (j z))
      (h.section_meas (j z)) (h.integrable (j z)) (h.unit (j z))
    simpa only [density] using hx
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  refine ⟨Filter.Eventually.of_forall hi,?_⟩
  have hp (p : Torus s × Ext.Dual M) : 0 ≤ density M H j p := by unfold density; positivity
  apply Integrable.of_bound (hm.norm.stronglyMeasurable.integral_prod_right' (ν := Ext.μ Mᵀ)).aestronglyMeasurable 1
  apply Filter.Eventually.of_forall
  intro z
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  simp only [Real.norm_of_nonneg (hp _)]
  exact h.fourth_le (j z)

theorem density_eq (hj : Measurable j) :
    (∫ p, density M H j p ∂(haar s).prod (Ext.μ Mᵀ)) = moment M H j :=
  integral_prod _ (h.density_integrable hj)

theorem moment_le (hj : Measurable j) : moment M H j ≤ 1 := by
  apply (integral_mono (h.density_integrable hj).integral_prod_left (integrable_const (1:ℝ))
    (fun z => h.fourth_le (j z))).trans
  simp

end Data
#print axioms Data.density_integrable
#print axioms Data.density_eq
#print axioms Data.moment_le

end Cyclic.Sharp.Fibre
