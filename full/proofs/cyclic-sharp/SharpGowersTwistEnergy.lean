import SharpGowersTwistCube
import SharpCoordExt

/-! Parseval on the extension with Haar in the base and counting
measure in the frequency fibre. -/
noncomputable section
open MeasureTheory Filter UnitAddTorus Finset
open scoped BigOperators ENNReal ComplexConjugate InnerProductSpace Matrix
namespace Cyclic.Sharp.Twist
set_option autoImplicit false

variable {d : ℕ} {M : IMat d} {B : Vec d → Vec d → ℝ}
variable {θ : Z d → ℂ} {f g : Vec d → ℂ}


theorem weight_nonneg (s : Ext M) : 0 ≤ weight B f s := sq_nonneg _

theorem row_integrable (hm : Measurable (Function.uncurry (row B f)))
    {C : ℝ} (hc : ∀ t x, ‖row B f t x‖ ≤ C) :
    Integrable (fun q : Torus d × Torus d => ‖row B f q.1 q.2‖^2)
      ((haar d).prod (haar d)) := by
  refine Integrable.of_bound (hm.norm.pow_const 2).aestronglyMeasurable (C^2)
    (Eventually.of_forall fun q => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (hc _ _) _

namespace Conditions
variable (h : Conditions M B θ f)
include h

theorem fibre_integrable (t : Torus d) :
    Integrable (fun k => weight B f (Ext.mk M t k)) Measure.count := by
  rw [integrable_count_iff]
  simp only [Real.norm_of_nonneg (weight_nonneg _)]
  exact (h.weight_row_sum t).summable

theorem weight_integrable : Integrable (weight B f) (Ext.μ M) := by
  let F := fun q : Torus d × Z d => weight B f (Ext.mk M q.1 q.2)
  have hm : Measurable F := h.measurable_weight.comp (Ext.mk_meas measurable_fst measurable_snd)
  change Integrable F ((haar d).prod Measure.count)
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  refine ⟨Eventually.of_forall h.fibre_integrable,?_⟩
  obtain ⟨C,hC⟩ := h.row_bound
  have he (t : Torus d) : (∫ k, ‖F (t,k)‖ ∂Measure.count) = ∫ x, ‖row B f t x‖^2 ∂haar d := by
    simp only [F,Real.norm_of_nonneg (weight_nonneg _)]
    rw [integral_countable (h.fibre_integrable t)]
    simpa [Measure.real_def] using (h.weight_row_sum t).tsum_eq
  simp only [he]
  exact (row_integrable h.row_measurable hC).integral_prod_left

theorem weight_mass : (∫ s, weight B f s ∂Ext.μ M) = normSq f ^ 2 := by
  rw [Ext.integral_sum _ h.weight_integrable]
  simp only [fun t => (h.weight_row_sum t).tsum_eq]
  obtain ⟨C,hC⟩ := h.row_bound
  have hI := row_integrable h.row_measurable hC
  have he (t x : Torus d) : ‖row B f t x‖^2 =
      ‖f (Ext.rep (x+t))‖^2 * ‖f (Ext.rep x)‖^2 := by
    rw [row,derivative,norm_mul,norm_mul,phase_norm,one_mul,Complex.norm_conj,
      h.norm_periodic.add x t,mul_pow]
  rw [integral_integral_swap (f := fun t x => ‖row B f t x‖^2) hI]
  have ht (x : Torus d) : (∫ t, ‖f (Ext.rep (x+t))‖^2 ∂haar d) = normSq f :=
    integral_add_left_eq_self (fun y => ‖f (Ext.rep y)‖^2) x
  simp only [he,integral_mul_const,ht,integral_const_mul]
  rw [sq]; rfl

theorem weight_square_integrable (hn : normSq f ≤ 1) :
    Integrable (fun s => weight B f s ^ 2) (Ext.μ M) := by
  simp only [sq]
  exact h.weight_integrable.mul_bdd (c := 1) h.measurable_weight.aestronglyMeasurable
    (Eventually.of_forall fun s => by
      rw [Real.norm_of_nonneg (weight_nonneg _)]
      exact h.weight_bound hn _)

theorem weight_square (hn : normSq f ≤ 1) :
    (∫ s, weight B f s ^ 2 ∂Ext.μ M) = ‖cubeMean f‖ := by
  have h0 (t : Torus d) : 0 ≤ moment B f t := integral_nonneg fun _ => sq_nonneg _
  rw [Ext.integral_sum _ (h.weight_square_integrable hn),h.cube_mean,Complex.norm_real,
    Real.norm_of_nonneg (integral_nonneg h0)]
  exact integral_congr_ae (Eventually.of_forall fun t => (h.weight_row_square t).tsum_eq)

end Conditions
#print axioms Conditions.weight_integrable
#print axioms Conditions.weight_mass
#print axioms Conditions.weight_square
end Cyclic.Sharp.Twist
