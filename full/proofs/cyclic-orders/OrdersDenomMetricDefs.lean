import OrdersVariableDefs
import OrdersLayersCochainDefs

/-! Uniform comparison of all low support moments with one family of signed faces. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Coefficients Denom.Exact Moments
open scoped Classical
set_option autoImplicit false

def MetricMoments (k j a b : ℕ) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ L : ℕ, 2 ≤ L → ∃ P₀ : ℕ, ∀ {p : ℕ} [Fact (Nat.Prime p)],
    P₀ ≤ p → ∀ {V : Type} [AddCommGroup V] [Module ℚ V] (B : Balls V), Short.Lift.Stable B →
    ∀ {D : ℕ} {η : ℝ}, 0 ≤ η → (C : ℝ)*η ≤ 1 → ∀ A : Word k → Params k (Domain p a b) → V,
    (Cube.values (Function.uncurry A)).card ≤ 2^L → MetricLaws B D A j η →
    ∃ (T : Domain p a b → V) (d : ℕ) (P : Fin d → V),
      d ≤ L^C ∧ (Cube.values T).card ≤ 2^(L^C) ∧
      (∀ i, Uses (L^C) (Cube.values (Function.uncurry A)) (P i)) ∧
      (∀ x, Uses (L^C) (Cube.values (Function.uncurry A)) (T x)) ∧
      Cube.pr (fun c => ¬∀ u : Word k, u.card ≤ j →
        Thick B (L^C*D) (IBox (L^C) P) (A u c - face u T c)) ≤ (C:ℝ)*η

end Cyclic.Orders.Agreement
end
