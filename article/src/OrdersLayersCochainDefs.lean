import OrdersFibreCoarseDefs
import OrdersMomentsBase

/-! Approximate integration with an integral coefficient box. The
cochain and both defects use the positive sign at the base point. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Coefficients Denom.Exact Moments
open scoped Classical
set_option autoImplicit false

def MetricCochain (k a b : ℕ) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → ∃ P : ℕ, ∀ {p : ℕ} [Fact (Nat.Prime p)],
    P ≤ p → ∀ {V : Type} [AddCommGroup V] [Module ℚ V] (B : Balls V), Short.Lift.Stable B →
    ∀ {D : ℕ} {η : ℝ}, 0 ≤ η → (C:ℝ)*η ≤ 1 → ∀ R : Params k (Domain p a b) → V,
    (Cube.values R).card ≤ 2^n →
    (∀ i, Cube.pr (fun z : Params k (Domain p a b) × Domain p a b =>
      ¬B.near D (R (grow i z.1 z.2) - R z.1 - R (tail i z.1 z.2))) ≤ η) →
    (∀ σ : Equiv.Perm (Fin k), Cube.pr (fun c : Params k (Domain p a b) =>
      ¬B.near D (R (c.1 ∘ σ,c.2) - R c)) ≤ η) →
    ∃ (T : Domain p a b → V) (d : ℕ) (U : Fin d → V),
      d ≤ n^C ∧ (Cube.values T).card ≤ 2^(n^C) ∧
      (∀ i, Uses (n^C) (Cube.values R) (U i)) ∧ (∀ x, Uses (n^C) (Cube.values R) (T x)) ∧
      Cube.pr (fun c => ¬Thick B (n^C*D) (IBox (n^C) U)
        (R c - alt (fun w => T (slot w c)))) ≤ (C:ℝ)*η

def TerminalAlphabet (k a b : ℕ) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → ∃ P : ℕ, ∀ {p : ℕ} [Fact (Nat.Prime p)],
    P ≤ p → ∀ {V : Type} [AddCommGroup V] [Module ℚ V] (q : Domain p a b → V)
      (S : Finset V) {η : ℝ}, 0 ≤ η → (C:ℝ)*η ≤ 1 → S.card ≤ 2^n →
    Cube.pr (fun c : Params k (Domain p a b) => alt (fun w => q (slot w c)) ∉ S) ≤ η →
    ∃ (g T : Domain p a b → V) (d : ℕ) (U : Fin d → V),
      d ≤ n^C ∧ (Cube.values T).card ≤ 2^(n^C) ∧
      (∀ i, Uses (n^C) S (U i)) ∧ (∀ x, Uses (n^C) S (T x)) ∧
      Cube.pr (fun x => g x + T x ≠ q x) ≤ (C:ℝ)*η ∧
      ∀ c : Params k (Domain p a b), IBox (n^C) U (alt (fun w => g (slot w c)))

end Cyclic.Orders.Agreement
end
