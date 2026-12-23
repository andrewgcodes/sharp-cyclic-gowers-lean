import SharpDescentMixedDefs
import SharpShortCharacters

/-! Horizontal selection with arbitrary bounded twists independent of z.
Each of the four square factors may depend jointly on z and its input. -/
noncomputable section
namespace Cyclic.Sharp
open MeasureTheory Finset
open scoped Classical
set_option autoImplicit false

abbrev TorusPair (d : ℕ) := Gowers.Args 2 (Torus d)
abbrev GridPair (p d : ℕ) := Gowers.Args 2 (Grid p d)

def mixedTest {d t : ℕ} (E : TorusPair d → Prop) (γ : TorusPair d → Z t)
    (ψ : TorusPair d → ℂ) (F : Torus t → Gowers.Slots 2 → Torus d → ℂ) (z : Torus t)
    (a : TorusPair d) (x : Torus d) : ℂ :=
  mixedR E γ ψ z a * ∏ w, F z w (x + Gowers.dot w a)

def MixedTorus : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ {d n t : ℕ}, 2 ≤ n →
    ∀ (E : TorusPair d → Prop) (γ : TorusPair d → Z t) (ψ : TorusPair d → ℂ)
      (F : Torus t → Gowers.Slots 2 → Torus d → ℂ),
    MeasurableSet {a | E a} → Measurable γ → (Set.range γ).Finite →
    Measurable ψ → (∀ w, Measurable fun zx : Torus t × Torus d => F zx.1 w zx.2) →
    (∀ a, ‖ψ a‖ ≤ 1) → (∀ z w x, ‖F z w x‖ ≤ 1) →
    eps n ≤ (∫ z, ‖∫ a, ∫ x, mixedTest E γ ψ F z a x ∂haar d ∂steps 2 d‖ ∂haar t) →
    ∃ W : Finset (Z t), rank W ≤ C*n^2 ∧
      eps (C*n) ≤ (steps 2 d).real {a | E a ∧ γ a ∈ W}

end Cyclic.Sharp
end
