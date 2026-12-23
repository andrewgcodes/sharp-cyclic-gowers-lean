import OrdersFlagDefs
import OrdersGowersFlagBasic

/-! Test the full fourth-power mass before integrating any one
frequency. The signal and both lists are preserved. -/
noncomputable section
namespace Cyclic.Orders.Flag
open Finset Gowers NearFour
open scoped Classical BigOperators
set_option autoImplicit false
variable {p r m : ℕ}

def testMean [NeZero p] (γ : Fin m → ZMod p) (w : ZMod p → ℝ) (f : ZMod p → ℂ)
    (V : X p r → Vec m →ₗ[ℝ] ℝ) :=
  𝔼 t, w t * 𝔼 a, 𝔼 b, (𝔼 h, avg (fourthFn f a b t) h * e (- V h (centered γ t))).re

def Symmetrize (r : ℕ) : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∃ C : ℕ, 1 ≤ C ∧ ∀ {p m d t : ℕ} [Fact (Nat.Prime p)],
    r < p → 2 ≤ t → d ≤ A*t^(r+1) →
    ∀ {f : ZMod p → ℂ} {γ : Fin m → ZMod p} {χ : Fin d → ZMod p}
      {Z : ZMod p → Vec m} {T : Tensor r m} {b : Fin r → X p r → Vec m →ₗ[ℝ] ℝ}
      {E : X p r → Prop} {ξ : X p r → ZMod p},
      Bdd f → Graph (A*t^2) f γ χ Z T b E ξ →
      ∃ T' : Tensor r m, ∃ s E' ξ', Packet (C*t^2) f γ χ Z T' s E' ξ'

end Cyclic.Orders.Flag
end
