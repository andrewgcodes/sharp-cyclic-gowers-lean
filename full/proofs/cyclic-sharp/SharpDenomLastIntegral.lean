import SharpDenomLastWeights
import SharpDenomLastTriple

/-! Integrability of the flat energy, including the inner integral at
every pair of shifts. The first three factors suffice for domination. -/

noncomputable section
namespace Cyclic.Sharp.Last
open MeasureTheory MeasureTheory.Measure
open scoped Classical BigOperators ENNReal
set_option autoImplicit false
variable {E : Type} [AddCommGroup E] [MeasurableSpace E] {r : ℕ}

namespace Weights
variable {m : Measure E} {p : E → Z r → ℝ} (h : Weights m p)
variable [MeasurableAdd₂ E]
include h

theorem density_inner (q : E × E) : Integrable (density p q) m := by
  have hm : Measurable (density p q) := h.density_meas.comp (measurable_const.prodMk measurable_id)
  refine h.integrable.mono_nonneg hm.aestronglyMeasurable
    (Filter.Eventually.of_forall (h.density_nonneg q)) (Filter.Eventually.of_forall fun x => ?_)
  have he := h.allCells_le (q,x)
  rw [← h.ofReal_density,h.full_eq] at he
  exact (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg (h.nonneg x))).mp he

variable [SigmaFinite m] [m.IsAddLeftInvariant]

theorem allCells_int : (∫⁻ z, allCells p z ∂(m.prod m).prod m) ≤ 1 := by
  apply (lintegral_mono h.allCells_bound).trans
  rw [triple4 m h.full_meas h.full_meas h.full_meas]
  exact mul_le_one' (mul_le_one' h.full_int h.full_int) h.full_int

theorem density_integrable : Integrable (Function.uncurry (density p)) ((m.prod m).prod m) := by
  refine ⟨h.density_meas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (f := Function.uncurry (density p))
    (Filter.Eventually.of_forall fun z => h.density_nonneg z.1 z.2)]
  simp only [Function.uncurry, h.ofReal_density]
  exact h.allCells_int.trans_lt ENNReal.one_lt_top

theorem density_outer :
    Integrable (fun q => ∫ x, density p q x ∂m) (m.prod m) :=
  h.density_integrable.integral_prod_left

theorem ofReal_energy :
    ENNReal.ofReal (energy m p) = ∫⁻ z, allCells p z ∂(m.prod m).prod m := by
  have he : energy m p = ∫ z, Function.uncurry (density p) z ∂(m.prod m).prod m :=
    (integral_prod _ h.density_integrable).symm
  rw [he,ofReal_integral_eq_lintegral_ofReal h.density_integrable
    (Filter.Eventually.of_forall fun z => h.density_nonneg z.1 z.2)]
  exact lintegral_congr h.ofReal_density

theorem energy_cells :
    ENNReal.ofReal (energy m p) =
      ∑' i, ∑' j, ∑' l, ∫⁻ z, cell p i j l z ∂(m.prod m).prod m := by
  rw [h.ofReal_energy]
  unfold allCells
  rw [lintegral_tsum (fun i => (Measurable.tsum fun j =>
    Measurable.tsum (h.cell_meas i j)).aemeasurable)]
  apply tsum_congr
  intro i
  rw [lintegral_tsum (fun j => (Measurable.tsum (h.cell_meas i j)).aemeasurable)]
  exact tsum_congr fun j => lintegral_tsum fun l => (h.cell_meas i j l).aemeasurable

#print axioms density_inner
#print axioms density_integrable
#print axioms energy_cells
end Weights
end Cyclic.Sharp.Last
end
