import SharpDenomLastCoupling
import SharpNetworkDiscrete

/-! The final flat weight extraction. The rank bound depends only on
the energy exponent, with no loss from the dimensions or the base. -/

noncomputable section
namespace Cyclic.Sharp.Last
open MeasureTheory MeasureTheory.Measure
open scoped Classical BigOperators ENNReal
set_option autoImplicit false
variable {E : Type} [AddCommGroup E] [MeasurableSpace E] {r : ℕ}

namespace Weights
variable {m : Measure E} {p : E → Z r → ℝ} (h : Weights m p)
variable [MeasurableAdd₂ E] [SigmaFinite m] [m.IsAddLeftInvariant]
variable [MeasurableNeg E] [m.IsNegInvariant]
include h

theorem extract {n : ℕ} (hn : 2 ≤ n) (he : eps n ≤ energy m p) :
    ∃ W : Finset (Z r), rank W ≤ 142722*n ∧
      eps (142722*n) ≤ ∑ i ∈ W, ∫ x, p x i ∂m := by
  have hc := h.coupling he
  have _ := hc.finite
  obtain ⟨W,hr,hw⟩ := hc.discrete hn
  rw [ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)] at hw
  refine ⟨W,hr,hw.trans_eq ?_⟩
  change (marginal m p).real (W : Set (Z r)) = _
  rw [← sum_measureReal_singleton]
  exact Finset.sum_congr rfl (fun i _ => h.marginal_atom i)

#print axioms extract
end Weights
end Cyclic.Sharp.Last
end
