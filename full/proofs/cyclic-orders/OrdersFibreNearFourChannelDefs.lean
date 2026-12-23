import OrdersNearFourDefs

/-! Entropic Fourier channel for a finite small-doubling set. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open Finset
open Sharp (eps)
open scoped Classical BigOperators Pointwise ComplexConjugate
set_option autoImplicit false

def FourierChannel : Prop :=
  ∃ b : ℕ, 1 ≤ b ∧ ∀ {n : ℕ}, 2 ≤ n →
    ∀ {G : Type} [Fintype G] [AddCommGroup G], Real.log (Fintype.card G) ≤ (2:ℝ)^n →
    ∀ S : Finset (Fourier.Char G), S.Nonempty → (S+S).card ≤ 2^n*S.card →
    ∃ N : Law G, N.rd N ≤ b*n ∧
      (∀ {X : Type} [DecidableEq X] (u : Fourier.Char G → X), (S.image u).card ≤ 2^n →
        ∀ P : Law G, (∀ w, 0 < P.mass w → ∀ x ∈ S, ∀ y ∈ S, u x = u y →
          ‖(x-y) w - 1‖ ≤ eps (10*n)) → N.cost P ≤ b*n) ∧
      ∀ P : Law G, ∀ m : ℕ, N.cost P ≤ m →
        eps (b*(n+m)) ≤ 𝔼 x ∈ S, 𝔼 y ∈ S, ‖∑ w, (P.mass w:ℂ)*(x-y) w‖^2

end Cyclic.Orders.NearFour
end
