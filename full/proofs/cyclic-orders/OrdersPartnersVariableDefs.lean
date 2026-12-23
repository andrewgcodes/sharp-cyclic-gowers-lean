import OrdersVariableDefs
import OrdersDescentNPDiagonal
import OrdersShortAgreementRates

noncomputable section
namespace Cyclic.Orders.Agreement
open Finset
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false


open Coefficients Denom.Exact
open Cube (pr values)
variable {H : Type} [AddCommGroup H] {k j L b : ℕ}
    {F : Params k H → Word k → H → ℝ}

theorem NP.of_moment (hf : ∀ c w, NP j L (F c w)) (u : Word k) (c : Params k H) :
    NP j (2^k*L) (moment F u c) := by
  rw [← show Fintype.card (Word k) = 2^k by simp [Word]]
  apply NP.sum_fun
  intro w
  split
  · exact hf _ _
  · exact NP.const H j L 0

theorem NP.moment_uses {S : Finset (H → ℝ)} {f : H → ℝ}
    (hu : Uses b S f) (hs : ∀ v ∈ S, ∃ u c, moment F u c = v)
    (hf : ∀ c w, NP j L (F c w)) : NP j (b * (2^k * L)) f := by
  apply NP.of_uses hu
  intro v hv
  obtain ⟨u,c,rfl⟩ := hs v hv
  exact NP.of_moment hf u c

def VariableAssemble (k j : ℕ) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ {H : Type} [AddCommGroup H] [Fintype H] {L d : ℕ} {η ε : ℝ},
    2 ≤ L → d ≤ L →
    ∀ (g : H → ℝ) (S : Finset (H → ℝ)) (F : Params k H → Word k → H → ℝ)
      (T : H → H → ℝ) (P : Fin d → H → ℝ), S.card ≤ 2^L →
    (∀ f ∈ S, NP j L f) → (∀ c w, F c w ∈ S) → (values T).card ≤ 2^L →
    (∀ x, NP j L (T x)) → (∀ i, NP j L (P i)) →
    pr (fun c => ¬ alt (fun w => g (slot w c)) = ∑ w, F c w (slot w c)) ≤ η →
    pr (fun c => ¬∀ u : Word k, u.card ≤ j →
      Thick (npBalls H (j-1) L) L (IBox L P) (moment F u c - Moments.face u T c)) ≤ ε →
    Choice j (L^C) T ∧ MixedExpansion k j (L^C) (η + ε) (fun x => g x - T x x)

#print axioms NP.moment_uses

end Cyclic.Orders.Agreement
end
