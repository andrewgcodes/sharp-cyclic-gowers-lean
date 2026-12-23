import SharpObstructionUniform
import SharpCoordFree
import SharpDescentObstruction

/-! A single family for every tolerance and every pair of complexity
bounds. Arbitrary polynomial morphisms of the prime cycle are permitted. -/
noncomputable section
namespace Cyclic.Sharp
open Coord Balance Obstruction
open scoped BigOperators NNReal ComplexConjugate
set_option autoImplicit false

theorem periodic_lower (r : ℕ) (hr : 0 < r) :
    ∃ f : ∀ p : ℕ, [NeZero p] → ZMod p → ℂ,
      (∀ p [NeZero p], ∀ x, ‖f p x‖ = 1) ∧
      (∀ p [NeZero p], Odd p → (1/4:ℝ)^r ≤ Gowers.U 4 (f p)) ∧
      ∀ (M : ℕ) (L : ℝ≥0) (ε : ℝ), 0 < ε →
        ∃ P : ℕ, ∀ (p : ℕ) [NeZero p], Nat.Prime p → P ≤ p →
        ∀ d, d < r+(r+2).choose 2 → ∀ G : Model d, G.PresentationHeight M →
          ∀ g : ZMod p → Vec d, G.Polynomial g → ∀ F : G.Space → ℂ,
            (∀ x, ‖F x‖ ≤ 1) → LipschitzWith L F →
              ‖𝔼 x, f p x * conj (F (G.project (g x)))‖ ≤ ε := by
  obtain ⟨u,hu⟩ := free_cycles (model r)
  have h := uniform_morphisms hr hu
  rw [dimension] at h
  exact ⟨fun p _ => signal r (u p),fun p _ => signal_norm _,fun p _ hp => signal_lower hp _,h⟩

#print axioms periodic_lower
end Cyclic.Sharp
end
