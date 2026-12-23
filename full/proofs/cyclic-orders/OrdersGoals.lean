import OrdersHaarDefs
import OrdersCoordRealize
import OrdersDefs

/-! Target statements for sharp exponents and normalized readouts.
Here the rank parameter counts cube directions. The filtration length
in the Haar assertion is one less than the cyclic norm order. -/
noncomputable section
namespace Cyclic.Orders.Goal
open Sharp (eps)
open scoped NNReal BigOperators ComplexConjugate
set_option autoImplicit false

def ExactSparse (k : ℕ) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ {n : ℕ}, 2 ≤ n → ∀ {H V : Type}
    [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]
    (A : H → Prop) (q : H → V),
    eps n ≤ Cube.pr (exactCube (d := k) A q) →
    ∃ S : H → Prop, (∀ x, S x → A x) ∧ eps (C*n) ≤ Cube.pr S ∧ On q S (C*n^(k-1))

def ExactHaar (k : ℕ) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ {n : ℕ}, 2 ≤ n →
    Nil.HaarAt k n (C*n^(k-1)) (eps (C*n))

def Target (s exponent : ℕ) (normalized : Bool) : Prop :=
  ∃ (C : ℕ) (B : ℝ → ℝ), 1 ≤ C ∧ (∀ δ, 1 ≤ B δ) ∧
    ∀ (N : ℕ) [NeZero N] (δ : ℝ), 0 < δ → ∀ f : ZMod N → ℂ,
      (∀ x, ‖f x‖ ≤ 1) → δ ≤ Gowers.U s f →
      ∃ d : ℕ, (d:ℝ) ≤ C * Real.logb 2 (2/δ)^exponent ∧
        ∃ G : Nil.Model d, G.step = s-1 ∧ G.Realized ∧
        ∃ a : G.Point, a^N ∈ G.lattice ∧
          (normalized = true → ∀ i : ℕ, 0 < i → i < N → a^i ∉ G.lattice) ∧
        ∃ F : G.Space → ℂ, ∃ L : ℝ≥0, (L:ℝ) ≤ B δ ∧ (∀ x, ‖F x‖ ≤ 1) ∧
          LipschitzWith L F ∧ G.WordLipschitz L F ∧
          (normalized = true → ∀ x, ‖F x‖ + (L:ℝ) ≤ 1) ∧
          (δ/2)^C ≤ ‖𝔼 x, f x * conj (F (QuotientGroup.mk (a^x.val)))‖

def ExactUpper (s : ℕ) := Target s (s-2) false
def Normalized (s : ℕ) := ∃ exponent : ℕ, Target s exponent true
def Combined (s : ℕ) := Target s (s-2) true

def PeriodicLower (s : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1/4 →
    ∃ f : ∀ p : ℕ, [NeZero p] → ZMod p → ℂ,
      (∀ p [NeZero p], ∀ x, ‖f p x‖ ≤ 1) ∧
      ∀ (L : ℝ≥0) (η : ℝ), 0 < η → ∃ P : ℕ,
        ∀ (p : ℕ) [NeZero p], Nat.Prime p → P ≤ p →
          δ ≤ Gowers.U s (f p) ∧
          ∀ (d : ℕ) (G : Nil.Model d), G.step = s-1 → G.Realized →
          ∀ a : G.Point, a^p ∈ G.lattice →
          ∀ F : G.Space → ℂ, (∀ x, ‖F x‖ ≤ 1) → LipschitzWith L F →
          η ≤ ‖𝔼 x, f p x * conj (F (QuotientGroup.mk (a^x.val)))‖ →
          c * Real.logb 2 (2/δ)^(s-2) ≤ (d:ℝ)

end Cyclic.Orders.Goal
end
