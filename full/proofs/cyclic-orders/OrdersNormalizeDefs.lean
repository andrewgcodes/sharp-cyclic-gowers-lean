import OrdersQuantDefs
import OrdersCoordRealize

/-! Bit normalization reduces the Lipschitz bound from exponential to
polynomial in the bit budget. It preserves the original values exactly. -/
namespace Cyclic.Orders.Nil
set_option autoImplicit false

def Normalize (k : ℕ) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ {d B : ℕ}, 2 ≤ B → d ≤ B → ∀ (G : Model d), G.step = k →
    G.ChartBound ((2:ℝ)^B) →
      ∃ (e : ℕ) (J : Model e), e ≤ B^C ∧ J.step = k ∧ J.Realized ∧
        ∃ π : G.Hom J, (∀ x, integral (π.toFun x) ↔ integral x) ∧
          ∀ f, G.Decoder 1 ((2:ℝ)^B) f →
            ∃ F, J.Decoder 1 ((B:ℝ)^C) F ∧ ∀ x, F (π.toFun x) = f x

end Cyclic.Orders.Nil
