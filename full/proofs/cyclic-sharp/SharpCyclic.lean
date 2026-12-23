import SharpHaar
import SharpRegularTransfer

/-! The sharp periodic cyclic conclusion with the finite-test regularity
input left explicit. The compact-model compression is unconditional. -/
noncomputable section
namespace Cyclic.Sharp
open scoped NNReal BigOperators ComplexConjugate
set_option autoImplicit false

theorem cyclic_sharp (reg : Regular.Regularity) :
    ∃ (C : ℕ) (B : ℝ → ℝ), 1 ≤ C ∧ (∀ δ, 1 ≤ B δ) ∧
      ∀ (N : ℕ) [NeZero N] (δ : ℝ), 0 < δ → δ ≤ 1 → ∀ f : ZMod N → ℂ,
        (∀ x, ‖f x‖ ≤ 1) → δ ≤ Gowers.U 4 f →
        ∃ d : ℕ, (d:ℝ) ≤ C * (Real.logb 2 (2/δ))^2 ∧
          ∃ G : Coord.Model d, G.Realized ∧ ∃ g : G.Point, g^N ∈ G.lattice ∧
            ∃ F : G.Space → ℂ, ∃ L : ℝ≥0, (L:ℝ) ≤ B δ ∧
              (∀ x, ‖F x‖ ≤ 1) ∧ LipschitzWith L F ∧ G.WordLipschitz L F ∧
              (δ/2)^C ≤ ‖𝔼 x, f x * conj (F (QuotientGroup.mk (g ^ x.val)))‖ :=
  Regular.cyclic_of_regularity reg haar_tests

#print axioms haar_tests
#print axioms cyclic_sharp
end Cyclic.Sharp
end
