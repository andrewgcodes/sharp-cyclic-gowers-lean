import OrdersNetworkNearFourPower

/-! A law supported on a thin Bohr set. Its difference law is nearly
invariant under every displacement in the same initial Bohr set. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open scoped Classical BigOperators
set_option autoImplicit false

def FourierMask : Prop :=
  ∀ a : ℕ, 1 ≤ a → ∃ b : ℕ, 1 ≤ b ∧ ∀ {n r : ℕ}, 2 ≤ n → r ≤ 2^(a*n) →
    ∀ {G : Type} [Fintype G] [AddCommGroup G],
    Real.log (Fintype.card G) ≤ (2:ℝ)^n → ∀ D : Finset (Fourier.Char G),
      ∃ V : Law G,
        (∀ w, 0 < (convPow (V.dif V) r).mass w →
          ∀ x ∈ D, ‖x w - 1‖ ≤ Sharp.eps (10*n)) ∧
        (∀ w : G, (∀ x ∈ D, ‖x w - 1‖ ≤ Sharp.eps (b*n)) →
          ∀ y : Fourier.Char G, ‖y w - 1‖ * ‖∑ z, ((V.dif V).mass z:ℂ) * y z‖ ≤
            Sharp.eps (a*n))

end Cyclic.Orders.NearFour
end
