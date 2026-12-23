import OrdersExactFourCore
import OrdersExactFourExponent
import OrdersMomentsExactFour
import OrdersIntervals
import OrdersNearFour

/-! Normalized fourth-order inversion at the least possible
dimension exponent. The cyclic and interval statements use
different ambient periods. -/
noncomputable section
namespace Cyclic.Orders
open NearFour
open scoped NNReal BigOperators ComplexConjugate
set_option autoImplicit false

theorem dyadic_square : Dyadic 8 16 :=
  Exact.square_of_skew (Exact.skew_step Exact.graphCoordinates)

theorem combined_four : Goal.Combined 4 := combined_of_dyadic dyadic_square

theorem normalized_square :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ (N : ℕ) [NeZero N] (δ : ℝ), 0 < δ →
      ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) → δ ≤ Gowers.U 4 f →
      ∃ d : ℕ, (d:ℝ) ≤ C * Real.logb 2 (2/δ)^(2:ℕ) ∧
        ∃ G : Nil.Model d, G.step = 3 ∧ G.Realized ∧
          G.Rationality 1 ∧ G.PresentationHeight 1 ∧
        ∃ a : G.Point, a^N ∈ G.lattice ∧ (∀ i : ℕ, 0 < i → i < N → a^i ∉ G.lattice) ∧
        ∃ F : G.Space → ℂ, ∃ L : ℝ≥0, LipschitzWith L F ∧ G.WordLipschitz L F ∧
          (∀ x, ‖F x‖ + (L:ℝ) ≤ 1) ∧
          (δ/2)^C ≤ ‖𝔼 x, f x * conj (F (QuotientGroup.mk (a^x.val)))‖ :=
  normalized_of_dyadic dyadic_square

theorem normalized_square_paper :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ (N : ℕ) [NeZero N] (δ : ℝ), 0 < δ →
      ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) → δ ≤ Gowers.U 4 f →
      ∃ d : ℕ, (d:ℝ) ≤ C * Real.logb 2 (2/δ)^(2:ℕ) ∧
        ∃ G : Nil.Model d, G.step = 3 ∧ G.Realized ∧ G.PaperPresentation ∧
        ∃ a : G.Point, a^N ∈ G.lattice ∧ (∀ i : ℕ, 0 < i → i < N → a^i ∉ G.lattice) ∧
        ∃ F : G.Space → ℂ, ∃ L : ℝ≥0, G.PaperLipschitz L F ∧
          (∀ x, ‖F x‖ + (L:ℝ) ≤ 1) ∧
          (δ/2)^C ≤ ‖𝔼 x, f x * F (QuotientGroup.mk (a^x.val))‖ :=
  normalized_paper_of_dyadic dyadic_square

theorem normalized_square_interval :
    ∃ C : ℕ, 1 ≤ C ∧
      ∀ (N : ℕ) [NeZero N] (δ : ℝ), 0 < δ → δ ≤ 1 →
      ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) → δ ≤ Interval.U 4 f →
      ∃ d : ℕ, (d:ℝ) ≤ C * Real.logb 2 (2/δ)^(2:ℕ) ∧
        ∃ G : Nil.Model d, G.step = 3 ∧ G.Realized ∧ G.PaperPresentation ∧
        ∃ a : G.Point, a^(8*N) ∈ G.lattice ∧ (∀ i : ℕ, 0 < i → i < 8*N → a^i ∉ G.lattice) ∧
        ∃ F : G.Space → ℂ, ∃ L : ℝ≥0, G.PaperLipschitz L F ∧
          (∀ x, ‖F x‖ + (L:ℝ) ≤ 1) ∧
          (δ/2)^C ≤ ‖𝔼 x, f x * F (QuotientGroup.mk (a^x.val))‖ :=
  interval_of_combined 4 combined_four

theorem minimum_normalized_exponent :
    IsLeast {e : ℝ | NormalizedFourth e} 2 :=
  NormalizedFourth.least (dyadic_square.normalized (by decide) (by norm_num))

#print axioms dyadic_square
#print axioms combined_four
#print axioms normalized_square
#print axioms normalized_square_paper
#print axioms normalized_square_interval
#print axioms minimum_normalized_exponent
end Cyclic.Orders
end
