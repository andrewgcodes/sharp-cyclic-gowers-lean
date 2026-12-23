import OrdersLayersExactFourOutput
import OrdersCoordExactFourDefs
import OrdersLowerExactFourDefs

/-! The common precision in Selected and Kernel is determined before
the integer scale and the prime. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.Cubic
open Gowers
open Sharp (eps)
set_option autoImplicit false

def Primitive : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∃ C : ℕ, 4 ≤ C ∧ ∀ t : ℕ, 2 ≤ t → ∃ P : ℕ,
    ∀ {p m r : ℕ} [Fact (Nat.Prime p)], P ≤ p → ∀ {f : ZMod p → ℝ}
      {γ : Fin m → ZMod p} {χ : Fin r → ZMod p} {Z : ZMod p → Vec m}
      {T : Tri m} {s₁ s₂ : ZMod p} {E : ZMod p × ZMod p → Prop},
      Glue.unit f → r ≤ A*t^10 → Packet (A*t^8) f γ χ Z T s₁ s₂ E →
      ∃ e ≤ C*t^12, ∃ (U : Fin e → ZMod p) (w : ZMod p → ℝ),
        Kernel U (C*t^8) (C^2*t^8) w ∧ Selected (C*t^8) f (Bohr U (eps (C*t^8)))

def BuildCharts : Prop :=
  ∀ {n M u q p m r : ℕ} [NeZero p] {γ : Fin m → ZMod p} {χ : Fin r → ZMod p}
    {Z : ZMod p → Vec m} {W : ℝ},
    2 ≤ n → u ≤ n → q ≤ n → Projection γ χ u q ((2:ℝ)^n) W M →
    Lifts n Z → StableGrid n Z → (∀ x, Congruent γ x (Z x)) →
      Nonempty (Charts (100*n) M γ χ Z (smallActive γ χ W))

end Cyclic.Orders.NearFour.Exact.Cubic
end
