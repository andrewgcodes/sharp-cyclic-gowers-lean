import OrdersVariableDefs

/-! One lower list works for all choices of a high support, the cube,
and the bounded row. All evaluations are at vertices of the input cube. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Finset
open scoped Classical
set_option autoImplicit false

def HighSingle (k j : ℕ) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ {H : Type} [AddCommGroup H] {L : ℕ}, 2 ≤ L →
    ∀ {f : H → ℝ}, NP j L f →
    ∃ d ≤ L^C, ∃ P : Fin d → H → ℝ, (∀ i, NP (j-1) (L^C) (P i)) ∧
      ∀ c : Params k H, ∀ u : Word k, j < u.card →
        ∃ z : Word k → Fin d → ℤ, (∀ w i, |z w i| ≤ (2:ℤ)^(L^C)) ∧
          Moments.diff u f c = ∑ w, ∑ i, (z w i:ℝ) * P i (slot w c)

def HighRows (k j : ℕ) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ {H : Type} [AddCommGroup H] {L d : ℕ}, 2 ≤ L → d ≤ L →
    ∀ F : Fin d → H → ℝ, (∀ i, NP j L (F i)) →
    ∃ r ≤ L^C, ∃ P : Fin r → H → ℝ, (∀ i, NP (j-1) (L^C) (P i)) ∧
      ∀ c : Params k H, ∀ u : Word k, j < u.card →
        ∀ a : Fin d → ℤ, (∀ i, |a i| ≤ (2:ℤ)^L) →
        ∃ z : Word k → Fin r → ℤ, (∀ w i, |z w i| ≤ (2:ℤ)^(L^C)) ∧
          Moments.diff u (fun x => ∑ i, (a i:ℝ) * F i x) c =
            ∑ w, ∑ i, (z w i:ℝ) * P i (slot w c)

end Cyclic.Orders.Agreement
end
