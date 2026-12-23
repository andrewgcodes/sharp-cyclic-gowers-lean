import SharpOptimal
import SharpDenomLieBound

/-! The precise obstruction in the class of degree at most three.
Only the fixed Lie rationality and Lipschitz bounds are used. The
competing integer curve is unrestricted at the endpoints. -/
noncomputable section
namespace Cyclic.Sharp
open Coord Obstruction
open scoped NNReal BigOperators ComplexConjugate
set_option autoImplicit false

theorem segment_lower (r : ℕ) (hr : 0 < r) :
    ∃ f : ∀ p : ℕ, [NeZero p] → ZMod p → ℂ,
      (∀ p [NeZero p], ∀ x, ‖f p x‖ = 1) ∧
      (∀ p [NeZero p], (1/4:ℝ)^r ≤ Gowers.U 4 (f p)) ∧
      ∀ (M : ℕ) (L : ℝ≥0) (ε : ℝ), 0 < ε →
        ∃ P : ℕ, ∀ (p : ℕ) [NeZero p], Nat.Prime p → P ≤ p →
          ∀ d, d < r+(r+2).choose 2 → ∀ G : Model d, G.Rationality M →
            ∀ g : ℤ → Vec d, G.Curve g → ∀ F : G.Space → ℂ, (∀ x, ‖F x‖ ≤ 1) →
              (LipschitzWith L F ∨ G.WordLipschitz L F) →
                ‖𝔼 x, f p x * conj (F (G.project (g x.val)))‖ ≤ ε := by
  obtain ⟨f,hf,hu,hc⟩ := exact_family r hr
  refine ⟨f,hf,hu,?_⟩
  intro M L ε he
  obtain ⟨B,hB⟩ := presentation_bound (dim r) M
  obtain ⟨P,hP⟩ := hc B L ε he
  refine ⟨P,?_⟩
  intro p _ hp ht d hd G hG g hg F hF hl
  rw [← dimension] at hd
  exact hP p hp ht d hd G (hB hd.le G hG) g hg F hF (hl.elim (G.word_lipschitz) id)

#print axioms segment_lower
#print axioms optimal_dimension
end Cyclic.Sharp
end
