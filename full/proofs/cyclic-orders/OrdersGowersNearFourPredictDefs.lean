import OrdersBracketNearFourDefs

/-! Enlargement of a regular lift stack by a linear number of
coordinates to ensure exact recovery of short displacements. -/
namespace Cyclic.Orders.NearFour
set_option autoImplicit false

def StablePredict : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → ∃ R : ℕ,
    ∀ {p r : ℕ} [Fact (Nat.Prime p)], R ≤ p → ∀ Y : ZMod p → Vec r,
    Lifts (A*n) Y → ∃ s : ℕ, ∃ Z : ZMod p → Vec (r+s),
      Lifts (C*n) Z ∧ StableGrid (C*n) Z ∧ ∀ x i, Z x (i.castAdd s) = Y x i

end Cyclic.Orders.NearFour
