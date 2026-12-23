import SharpBalanceDirect
import SharpGowersDistributed
import SharpControlReduce

/-!
# The sharp cyclic inverse theorem

The prime argument uses finite-character equidistribution, reduction
of the sum of the weights, and an energy increment. Neither nilspace
regularity nor a nilsequence counting theorem is an assumption.
-/
noncomputable section
namespace Cyclic.Sharp
open scoped NNReal BigOperators ComplexConjugate
set_option autoImplicit false

theorem finite_prime : Transfer.FinitePrime :=
  Balance.direct_prime Balance.distributed (fun L => L.reduce)

theorem cyclic_four :
    ∃ (C : ℕ) (B : ℝ → ℝ), 1 ≤ C ∧ (∀ δ, 1 ≤ B δ) ∧
      ∀ (N : ℕ) [NeZero N] (δ : ℝ), 0 < δ → δ ≤ 1 → ∀ f : ZMod N → ℂ,
        (∀ x, ‖f x‖ ≤ 1) → δ ≤ Gowers.U 4 f →
        ∃ d : ℕ, (d:ℝ) ≤ C * (Real.logb 2 (2/δ))^2 ∧
          ∃ G : Coord.Model d, G.Realized ∧ ∃ g : G.Point, g^N ∈ G.lattice ∧
            ∃ F : G.Space → ℂ, ∃ L : ℝ≥0, (L:ℝ) ≤ B δ ∧
              (∀ x, ‖F x‖ ≤ 1) ∧ LipschitzWith L F ∧ G.WordLipschitz L F ∧
              (δ/2)^C ≤ ‖𝔼 x, f x * conj (F (QuotientGroup.mk (g ^ x.val)))‖ :=
  upper_of_finite finite_prime

#print axioms finite_prime
#print axioms cyclic_four
end Cyclic.Sharp
end
