import OrdersNearFourDyadic
import OrdersNearFourPairs
import OrdersBracketNearFourPrime
import OrdersUnitsExactFourScale

/-! A normalized inverse estimate with any fixed positive
loss in the dimension exponent. The same orbit satisfies
both metric bounds and has least period equal to the modulus. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open scoped NNReal BigOperators ComplexConjugate
set_option autoImplicit false

theorem inverse (b : ℕ) (hb : 1 ≤ b) : Inverse b :=
  dyadic_rate (b := b) (e := 2*(b+1)) (prime_of_pairs b hb (pairs b hb))

theorem near_normalized {ε : ℝ} (h : 0 < ε) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ (N : ℕ) [NeZero N] (δ : ℝ), 0 < δ →
      ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) → δ ≤ Gowers.U 4 f →
      ∃ d : ℕ, (d:ℝ) ≤ C * Real.logb 2 (2/δ)^(2+ε) ∧
        ∃ G : Nil.Model d, G.step = 3 ∧ G.Realized ∧
          G.Rationality 1 ∧ G.PresentationHeight 1 ∧
        ∃ a : G.Point, a^N ∈ G.lattice ∧ (∀ i : ℕ, 0 < i → i < N → a^i ∉ G.lattice) ∧
        ∃ F : G.Space → ℂ, ∃ L : ℝ≥0, LipschitzWith L F ∧ G.WordLipschitz L F ∧
          (∀ x, ‖F x‖ + (L:ℝ) ≤ 1) ∧
          (δ/2)^C ≤ ‖𝔼 x, f x * conj (F (QuotientGroup.mk (a^x.val)))‖ :=
  normalized_epsilon_of_inverse inverse h
theorem near_paper {ε : ℝ} (h : 0 < ε) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ (N : ℕ) [NeZero N] (δ : ℝ), 0 < δ →
      ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) → δ ≤ Gowers.U 4 f →
      ∃ d : ℕ, (d:ℝ) ≤ C * Real.logb 2 (2/δ)^(2+ε) ∧
        ∃ G : Nil.Model d, G.step = 3 ∧ G.Realized ∧ G.PaperPresentation ∧
        ∃ a : G.Point, a^N ∈ G.lattice ∧ (∀ i : ℕ, 0 < i → i < N → a^i ∉ G.lattice) ∧
        ∃ F : G.Space → ℂ, ∃ L : ℝ≥0, G.PaperLipschitz L F ∧
          (∀ x, ‖F x‖ + (L:ℝ) ≤ 1) ∧
          (δ/2)^C ≤ ‖𝔼 x, f x * F (QuotientGroup.mk (a^x.val))‖ :=
  normalized_paper_epsilon_of_inverse inverse h

#print axioms inverse
#print axioms near_normalized
#print axioms near_paper
end Cyclic.Orders.NearFour
end
