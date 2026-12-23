import OrdersDenomFillingBridge
import OrdersLowerPrimitive

/-! Sparse filling over arbitrary powers of a sufficiently large prime.
Rational coefficients need no height restriction, including when the
original error radius is zero. -/

noncomputable section
namespace Cyclic.Orders.Agreement
open Moments
open scoped Classical BigOperators
set_option autoImplicit false

theorem sparse_filling (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ t : ℕ, ∃ P : ℕ, ∀ {p a b : ℕ} [Fact (Nat.Prime p)], P ≤ p →
    ∀ {V : Type} [AddCommGroup V] [Module ℚ V] (B : Balls V), Short.Lift.Stable B →
    ∀ {D : ℕ} (R : Params k (Domain p a b) → V),
      (∀ i c y, B.near D (R (grow i c y) - R c - R (tail i c y))) →
      (∀ (σ : Equiv.Perm (Fin k)) c, B.near D (R (c.1 ∘ σ,c.2) - R c)) →
      ∀ {u : ℕ}, u ≤ t → ∀ (c : Fin u → Params k (Domain p a b)) (q : Fin u → ℚ),
        (∑ i, q i • alt (fun w => (Pi.single (slot w (c i)) 1 : Domain p a b → ℚ))) = 0 →
        B.near ((t+2)^C*D) (∑ i, q i • R (c i)) :=
  Filling.bridge k (lattice_primitive k hk)

#print axioms sparse_filling
end Cyclic.Orders.Agreement
end
