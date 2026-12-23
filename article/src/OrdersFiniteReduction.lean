import OrdersControlTransferPositive
import OrdersUnit

/-! Reduction of the linear periodic theorem, including both height bounds,
to finitely many prime tests of controlled dimension. No uniform bound on
the coefficients or Lipschitz constants of those tests is required. -/
noncomputable section
namespace Cyclic.Orders
open scoped NNReal BigOperators ComplexConjugate
set_option autoImplicit false

def CyclicUpper (s : ℕ) : Prop :=
  ∃ (C : ℕ) (B : ℝ → ℝ), 1 ≤ C ∧ (∀ δ, 1 ≤ B δ) ∧
    ∀ (N : ℕ) [NeZero N] (δ : ℝ), 0 < δ → ∀ f : ZMod N → ℂ,
      (∀ x, ‖f x‖ ≤ 1) → δ ≤ Gowers.U s f →
      ∃ d : ℕ, (d:ℝ) ≤ C * (Real.logb 2 (2/δ))^C ∧
        ∃ G : Nil.Model d, G.step = s-1 ∧ G.Realized ∧ ∃ a : G.Point, a^N ∈ G.lattice ∧
          ∃ F : G.Space → ℂ, ∃ L : ℝ≥0, (L:ℝ) ≤ B δ ∧ (∀ x, ‖F x‖ ≤ 1) ∧
            LipschitzWith L F ∧ G.WordLipschitz L F ∧
            (δ/2)^C ≤ ‖𝔼 x, f x * conj (F (QuotientGroup.mk (a^x.val)))‖

theorem cyclic_of_prime {s : ℕ} (hs : 2 ≤ s) (h : Nil.Transfer.FinitePrime s) :
    CyclicUpper s :=
  Nil.upper_of_finite_pos hs Nil.unit_embed h

#print axioms cyclic_of_prime
end Cyclic.Orders
end
