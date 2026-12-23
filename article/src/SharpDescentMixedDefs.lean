import SharpShortDefs
import GowersGraph

/-! Mixed finite graph interface, with an arbitrary bounded coefficient
at each pair of directions independent of the torus variable. -/
noncomputable section
namespace Cyclic.Sharp
open MeasureTheory UnitAddTorus Finset
open scoped Classical ComplexConjugate
set_option autoImplicit false

def mixedR {H : Type} {t : ℕ} (E : Gowers.Args 2 H → Prop) (γ : Gowers.Args 2 H → Z t)
    (ψ : Gowers.Args 2 H → ℂ) (z : Torus t) (a : Gowers.Args 2 H) :=
  if E a then ψ a * conj (mFourier (γ a) z) else 0

def MixedFinite : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ {H : Type} [AddCommGroup H] [Fintype H] {n t : ℕ}, 2 ≤ n →
    ∀ (E : Gowers.Args 2 H → Prop) (γ : Gowers.Args 2 H → Z t)
      (ψ : Gowers.Args 2 H → ℂ) (F : Torus t → Gowers.Slots 2 → H → ℂ),
    (∀ a, ‖ψ a‖ ≤ 1) → (∀ z w x, ‖F z w x‖ ≤ 1) →
    (∀ w x, Measurable fun z => F z w x) →
    eps n ≤ (∫ z, ‖Gowers.form (mixedR E γ ψ z) (F z)‖ ∂haar t) →
    ∃ W : Finset (Z t), rank W ≤ C*n^2 ∧ eps (C*n) ≤ Cube.pr (fun a => E a ∧ γ a ∈ W)

end Cyclic.Sharp
