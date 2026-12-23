import OrdersMomentsAgreementDefs

/-! The common top contribution and the primitive on a prime-power
cover differ by a single fixed list on the original vertices. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open scoped BigOperators
set_option autoImplicit false

def Carry (k e a b : ℕ) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ L : ℕ, 2 ≤ L → ∃ P : ℕ, ∀ {p : ℕ} [Fact (Nat.Prime p)], P ≤ p →
    ∀ ρ : Domain p (a*(k-1)) b →+ Domain p a b,
    (∀ n : Fin b → ℤ, ρ (fun i => (n i : ZMod (p^(a*(k-1))))) = fun i => (n i : ZMod (p^a))) →
    ∀ {m : ℕ}, m ≤ L → ∀ (F v : Fin m → Domain p a b → ℝ),
    (∀ j, NP e L (F j)) → (∀ j, IntegralLift (k-e) L (v j)) →
    ∃ Z : Domain p (a*(k-1)) b → ℝ, NP (k-1) (L^C) Z ∧
      ∃ r ≤ L^C, ∃ B : Fin r → Domain p a b → ℝ, (∀ i, NP (e-1) (L^C) (B i)) ∧
      ∀ (x : Params k (Domain p (a*(k-1)) b)) (c : Params k (Domain p a b)),
      (∀ t, ρ (slot t x) = slot t c) → ∀ w : Fin m → Word k → ℤ,
      (∀ j t, |w j t| ≤ (2:ℤ)^L) → (∀ j, Star e (w j) (v j) c) →
      ∃ z : Word k → Fin r → ℤ, (∀ t i, |z t i| ≤ (2:ℤ)^(L^C)) ∧
        (∑ j, ∑ t, (w j t : ℝ) * F j (slot t c)) - alt (fun t => Z (slot t x)) =
          ∑ t, ∑ i, (z t i : ℝ) * B i (slot t c)

end Cyclic.Orders.Agreement
end
