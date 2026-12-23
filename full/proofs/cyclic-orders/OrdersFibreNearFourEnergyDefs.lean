import OrdersNearFourDefs

/-! A popular collection of simultaneous character estimates on most
differences yields uniform estimates on a single popular subset. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open Finset
open Sharp (eps)
open scoped Classical BigOperators Pointwise ComplexConjugate
set_option autoImplicit false

def Amplify : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∃ a : ℕ, 1 ≤ a ∧ ∀ A : ℕ, 1 ≤ A →
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {n : ℕ}, 2 ≤ n →
    ∀ {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I],
    Real.log (Fintype.card G) ≤ (2:ℝ)^n →
    ∀ (S D : Finset (Fourier.Char G)), S.Nonempty → (S+S).card ≤ 2^n*S.card →
    D ⊆ S-S → S.card ≤ 2^(A*n)*D.card →
    ∀ (p : Law I) (E : I → Prop) (B : I → G → Prop), eps (A*n) ≤ p.probability E →
    (∀ i, E i → (1-ε)*D.card ≤
      ((D.filter fun y => ∀ w, B i w → ‖y w - 1‖ ≤ eps (a*n)).card:ℝ)) →
    ∃ T ⊆ S, S.card ≤ 2^(C*n)*T.card ∧ ∃ E' : I → Prop, (∀ i, E' i → E i) ∧
      eps (C*n) ≤ p.probability E' ∧ ∀ i, E' i → ∀ x ∈ T, ∀ y ∈ T, ∀ w,
        B i w → ‖(x-y) w - 1‖ ≤ 1/2

end Cyclic.Orders.NearFour
end
