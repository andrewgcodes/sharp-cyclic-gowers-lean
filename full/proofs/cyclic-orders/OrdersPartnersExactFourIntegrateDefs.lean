import OrdersMomentsExactFourSkewDefs
import OrdersControlExactFourDefs

noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Finset
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false


open Gowers
open Sharp (eps)

def Integrate : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → ∃ R : ℕ,
    ∀ {p : ℕ} [Fact (Nat.Prime p)], R ≤ p → ∀ {d r : ℕ}, d ≤ A*n^2 → r ≤ A*n^2 →
    ∀ (f : ZMod p → ℂ) (U : Fin d → ZMod p) (u : Fin r → ZMod p) (b : Fin r → ℤ),
      Bdd f → SymmetricData (A*n) f U u b →
      ∃ g, Block (C*n^2) (C*n) g ∧ Bdd g ∧ eps (C*n) ≤ corr f g

#print Integrate

end Cyclic.Orders.NearFour.Exact
end
