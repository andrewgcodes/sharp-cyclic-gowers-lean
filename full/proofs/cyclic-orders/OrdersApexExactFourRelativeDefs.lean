import OrdersCoefficientsExactFourDefs
import OrdersNearFourBlockDefs

/-! A large relative Fourier mass returns a quadratic block test
whose size and seminorm are uniform in the prime. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Finset Gowers
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false

def QuadraticReturn : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → ∃ R : ℕ,
    ∀ {p : ℕ} [Fact (Nat.Prime p)], R ≤ p → ∀ {d : ℕ}, d ≤ A*n^2 →
    ∀ (f : ZMod p → ℂ) (U : Fin d → ZMod p) (P : Finset (ZMod p)),
      Bdd f → (∀ h ∈ P, InBox U (A*n) h) →
      eps (A*n) ≤ 𝔼 a, 𝔼 b, ∑ h ∈ P, ‖hat (delta a (delta b f)) h‖^2 →
      ∃ g, Block (C*n^2) (C*n) g ∧ Bdd g ∧ eps (C*n) ≤ corr f g

end Cyclic.Orders.NearFour.Exact
end
