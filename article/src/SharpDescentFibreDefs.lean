import SharpShortMixedDefs
import SharpCoordExt

/-! Mixed square extraction for the noncompact extension. -/
noncomputable section
namespace Cyclic.Sharp.Fibre
open MeasureTheory
set_option autoImplicit false

abbrev Mat (d m : ℕ) := Matrix (Fin m) (Fin d) ℤ

variable {d m t : ℕ}

def S (M : Mat d m) (H : Torus t → Ext M → ℂ) (z : Torus t) (q : Ext M × Ext M) :=
  ∫ x, Gowers.delta q.1 (Gowers.delta q.2 (H z)) x ∂Ext.μ M

def Statement : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ {d m t n : ℕ}, 2 ≤ n →
    ∀ (M : Mat d m) (H : Torus t → Ext M → ℂ) (q : TorusPair d → Ext M × Ext M),
    Measurable (Function.uncurry H) →
    (∀ z a, Summable (fun l => ‖H z (Ext.mk M a l)‖)) →
    (∀ z a, (∑' l, ‖H z (Ext.mk M a l)‖) ≤ 1) →
    Measurable q → (∀ a, (q a).1.base = a 0) → (∀ a, (q a).2.base = a 1) →
    ∀ (E : TorusPair d → Prop) (γ : TorusPair d → Z t),
    MeasurableSet {a | E a} → Measurable γ → (Set.range γ).Finite →
    eps n ≤ ‖∫ z, ∫ a, mixedR E γ (fun _ => 1) z a * S M H z (q a)
      ∂steps 2 d ∂haar t‖ →
    ∃ W : Finset (Z t), rank W ≤ C*n^2 ∧
      eps (C*n) ≤ (steps 2 d).real {a | E a ∧ γ a ∈ W}

end Cyclic.Sharp.Fibre
