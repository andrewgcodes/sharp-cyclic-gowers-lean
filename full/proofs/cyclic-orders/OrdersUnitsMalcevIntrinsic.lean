import OrdersUnitsMalcev
import OrdersMalcevLaw

/-! Eliminate the coordinate-law premise. In particular the following
coefficient identity uses only the external frame and the smoothness
of its chart and inverse. -/
noncomputable section
namespace Cyclic.Orders.Nil.Malcev.Frame
open scoped ContDiff Manifold commutatorElement
set_option autoImplicit false
variable {d : ℕ} {H E : Type} [Group H]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] [ChartedSpace E H]
  [LieGroup 𝓘(ℝ,E) ∞ H] (P : Frame d H)
  (hf : ContMDiff 𝓘(ℝ,Vec d) 𝓘(ℝ,E) ∞ P.chart)
  (hi : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,Vec d) ∞ P.chart.symm)

theorem intrinsic_coefficient (i j k : Fin d) :
    (P.tangentBasis hf hi).repr ⁅P.tangent (E := E) i,P.tangent (E := E) j⁆ k =
      deriv (fun s : ℝ => deriv (fun t : ℝ =>
        P.chart.symm ⁅P.axis i (Multiplicative.ofAdd s),P.axis j (Multiplicative.ofAdd t)⁆ k) 0) 0 := by
  rw [P.mixed_commutator P.law hf hi (P.tangentBasis hf hi) (P.tangentBasis_apply hf hi)]
  rw [P.tangentBasis_apply,P.tangentBasis_apply]

include hf hi in
theorem intrinsic_rationality_iff (M : ℕ) :
    (P.model P.law).Rationality M ↔
      ∃ b : Module.Basis (Fin d) ℝ (GroupLieAlgebra 𝓘(ℝ,E) H), (∀ i, b i = P.tangent i) ∧
        ∀ i j k, Model.RatHeight M (b.repr ⁅b i,b j⁆ k) := by
  constructor
  · intro h
    obtain ⟨b,hb⟩ := P.tangent_basis hf hi
    exact ⟨b,hb,(P.lie_rationality_iff P.law hf hi b hb M).mp h⟩
  rintro ⟨b,hb,h⟩
  exact (P.lie_rationality_iff P.law hf hi b hb M).mpr h

#print axioms intrinsic_coefficient
#print axioms intrinsic_rationality_iff
end Cyclic.Orders.Nil.Malcev.Frame
end
