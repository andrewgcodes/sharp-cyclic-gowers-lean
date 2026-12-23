import OrdersVariableDefs
import OrdersAgreementCover
import OrdersDescentNPBalls

/-! Interface between exactification of the common top rows and
the carry construction in the second forward step. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Finset Cube
open scoped Classical
set_option autoImplicit false
variable {k j a b L M d r : ℕ} {η : ℝ} {H K : Type} [AddCommGroup H] [AddCommGroup K]

def ReducedExpansion [Fintype H] (k j L : ℕ) (η : ℝ) (g : H → ℝ) : Prop :=
  ∃ d ≤ L, ∃ P : Fin d → H → ℝ, (∀ i, NP j L (P i)) ∧
    ∃ z : Params k H → Word k → Fin d → ℤ,
      (∀ c w i, |z c w i| ≤ (2:ℤ)^L) ∧ Moments.Laws (moment z) j η ∧
      ∃ S : Finset (H → ℝ), S.card ≤ 2^L ∧
        (∀ f ∈ S, (npBalls H (j-1) L).near L f) ∧
        pr (fun c : Params k H => ¬ ∃ f : Word k → H → ℝ, (∀ w, f w ∈ S) ∧
          alt (fun w => g (slot w c)) =
            ∑ w, ((∑ i, (z c w i:ℝ) * P i (slot w c)) + f w (slot w c))) ≤ η

def ForwardII (k j a b : ℕ) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ L : ℕ, 2 ≤ L → ∃ P : ℕ, ∀ {p : ℕ} [Fact (Nat.Prime p)],
    P ≤ p → ∀ {η : ℝ}, Sharp.eps L ≤ η → C*η ≤ 1 → ∀ g : Domain p a b → ℝ,
      MixedExpansion k j L η g → ∀ h : a ≤ a*(k-1),
      ∃ Z : Domain p (a*(k-1)) b → ℝ, NP (k-1) (L^C) Z ∧
        VertexExpansion k (j-1) (L^C) (C*η) (fun x => g (project p b h x) - Z x)
end Cyclic.Orders.Agreement
end
