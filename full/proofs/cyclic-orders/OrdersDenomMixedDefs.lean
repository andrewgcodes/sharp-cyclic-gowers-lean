import OrdersDefs
import SharpShortDefs
import GowersGraph

/-! Mixed finite graph interface, with an arbitrary bounded coefficient
at each tuple of directions independent of the torus variable. -/
noncomputable section
namespace Cyclic.Orders
open Sharp
open MeasureTheory UnitAddTorus Finset
open scoped Classical ComplexConjugate
set_option autoImplicit false

def mixedR (J : ℕ) {H : Type} {t : ℕ} (E : Gowers.Args J H → Prop) (γ : Gowers.Args J H → Z t)
    (ψ : Gowers.Args J H → ℂ) (z : Torus t) (a : Gowers.Args J H) :=
  if E a then ψ a * conj (mFourier (γ a) z) else 0

def MixedFinite (J : ℕ) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ {H : Type} [AddCommGroup H] [Fintype H] {n t : ℕ}, 2 ≤ n →
    ∀ (E : Gowers.Args J H → Prop) (γ : Gowers.Args J H → Z t)
      (ψ : Gowers.Args J H → ℂ) (F : Torus t → Gowers.Slots J → H → ℂ),
    (∀ a, ‖ψ a‖ ≤ 1) → (∀ z w x, ‖F z w x‖ ≤ 1) →
    (∀ w x, Measurable fun z => F z w x) →
    eps n ≤ (∫ z, ‖Gowers.form (mixedR J E γ ψ z) (F z)‖ ∂haar t) →
    ∃ W : Finset (Z t), rank W ≤ C*n^C ∧ eps (C*n) ≤ Cube.pr (fun a => E a ∧ γ a ∈ W)

end Cyclic.Orders
end
