import OrdersMomentsExactFourSkewDefs

/-! Initial transposed row test before the local skew correction. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Module Finset
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false

open Gowers

def InitialStep : Prop :=
  ∀ B : ℕ, 1 ≤ B → ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → ∃ R : ℕ,
    ∀ {p : ℕ} [Fact (Nat.Prime p)], R ≤ p → ∀ {d : ℕ}, d ≤ B*n^2 →
    ∀ (f : ZMod p → ℂ) (U : Fin d → ZMod p) (P : Finset (ZMod p)),
      Bdd f → (∀ h ∈ P, InBox U (B*n) h) →
      ∀ (D : ZMod p → Prop) (ξ : ZMod p → ZMod p), eps (B*n) ≤ Cube.pr D →
        RowMass (B*n) D f ξ P → GraphCover (B*n) D ξ U →
        ∃ d' ≤ C*n^2, ∃ r ≤ C*n^2, ∃ (V : Fin d' → ZMod p) (A : Fin r → ZMod p)
          (b : Fin r → ℤ), Skew.Contains V A b ∧ Skew.Test (C*n) f V (Skew.left A b)

end Cyclic.Orders.NearFour.Exact
end
