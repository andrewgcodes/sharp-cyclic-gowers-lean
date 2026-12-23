import OrdersNearFourWordDefs
import OrdersNearFourGap

/-! The same slopes work for every compatible quadruple. The
inverse length in the second bound is essential for long axes. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Slope
open Denom.Exact (IBox)
set_option autoImplicit false

def Interval : Prop :=
  ∀ {r m n : ℕ} {H : Type} [AddCommGroup H] {U : Vec r} {W : Submodule ℝ (Vec r)}
    {R : ℝ}, 32 * (2:ℝ)^n ≤ R → Gap U W R →
    ∀ (M : Fin m → ℕ), (∀ i, 1 ≤ M i) → ∀ (S : H → Prop) (h : H → Fin m → ℕ → ℝ),
      (∀ a, S a → ∀ i, h a i 0 = 0) →
      (∀ a, S a → ∀ i u v, u+v ≤ M i →
        IBox n U (h a i u + h a i v - h a i (u+v))) →
      ∃ F : H → Fin m → Y r,
        (∀ a, S a → ∀ i j, j ≤ M i →
          Small U W (2 * (2:ℝ)^n) ((h a i j,0) - j • F a i)) ∧
        ∀ q, Quad S q → (∀ i j, j ≤ M i → IBox n U (alt4 h q i j)) →
          ∀ i, Small U W (9 * (2:ℝ)^n / M i) (alt4 F q i)

end Cyclic.Orders.NearFour.Slope
end
