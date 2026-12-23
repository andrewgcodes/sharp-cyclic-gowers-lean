import OrdersCoordExactFourDefs
import OrdersGowersExactFourGoal

/-! Uniform skew tests for the measured trilinear packet. The
denominator, retained mass and outer radius are fixed before D,
which prescribes the final accuracy. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p m r : ℕ}

def SkewAt (γ : Fin m → ZMod p) (χ : Fin r → ZMod p) (T : Tri m)
    (q : ℕ) (ρ σ δ : ℝ) (z : Vec m) : Prop :=
  ∀ l x, smallActive γ χ ρ l → smallActive γ χ σ x →
    ∃ i : ℤ, |(q:ℝ) * Cubic.skew T l x z - i| ≤ δ

def Hall : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∃ C : ℕ, 1 ≤ C ∧ ∀ D : ℕ, 1 ≤ D → ∃ F : ℕ, 1 ≤ F ∧
    ∀ t : ℕ, 2 ≤ t → ∀ {p m r : ℕ} [NeZero p] {f : ZMod p → ℝ}
      {γ : Fin m → ZMod p} {χ : Fin r → ZMod p} {Z : ZMod p → Vec m}
      {T : Tri m} {s₁ s₂ : ZMod p} {E : ZMod p × ZMod p → Prop},
      Gowers.Glue.unit f → r ≤ A*t^10 → Packet (A*t^8) f γ χ Z T s₁ s₂ E →
      ∃ q : ℕ, 1 ≤ q ∧ q ≤ 2^(C*t^8) ∧ ∃ E' : ZMod p × ZMod p → Prop,
        (∀ h, E' h → E h) ∧ eps (C*t^8) ≤ Cube.pr E' ∧
        (∀ h, E' h → SkewAt γ χ T q (eps (F*t^10)) (eps (C*t^8)) (eps (D*t^10)) (edge Z s₁ h.1)) ∧
        (∀ h, E' h → SkewAt γ χ T q (eps (F*t^10)) (eps (C*t^8)) (eps (D*t^10)) (edge Z s₂ h.2)) ∧
        ∀ z, smallActive γ χ (eps (C*t^8)) z →
          SkewAt γ χ T q (eps (F*t^10)) (eps (C*t^8)) (eps (D*t^10)) z

end Cyclic.Orders.NearFour.Exact
end
