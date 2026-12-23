import OrdersNearFourBlockDefs

/-! A guarded chart on a lifted character tuple. On an actual carry
the starting amplitude must taper at least linearly in the shift. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open scoped Classical BigOperators
set_option autoImplicit false

def Stable {p r : ℕ} (B : ℝ) (u : ZMod p → Vec r) (w : ZMod p → ℂ) : Prop :=
  AffineLift u ∧ (∀ x, ‖u x‖ ≤ B) ∧ (∀ x, ‖w x‖ ≤ 1) ∧
    ∀ x y z, Nil.integral (u y - u x - z) →
      ‖w y - w x‖ ≤ B * ‖z‖ ∧ (u y - u x = z ∨ ‖w x‖ ≤ B * ‖z‖)

def CubicBlock : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∃ C : ℕ, 1 ≤ C ∧ ∀ {n p r : ℕ} [NeZero p], 2 ≤ n → r ≤ A*n →
    ∀ {u : ZMod p → Vec r} {w : ZMod p → ℂ}, Stable ((2:ℝ)^(A*n)) u w →
      ∀ (T : Vec r →ₗ[ℝ] Vec r →ₗ[ℝ] Vec r →ₗ[ℝ] ℝ) (a : ZMod p) (φ : ZMod p →+ ZMod p),
        Block (C*n^2) (C*n)
          (fun x => w (a+φ x) * Gowers.e (T (u (a+φ x)) (u (a+φ x)) (u (a+φ x))))

def QuadraticBlock : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∃ C : ℕ, 1 ≤ C ∧ ∀ {n p r : ℕ} [NeZero p], 2 ≤ n → r ≤ A*n^2 →
    ∀ {u : ZMod p → Vec r} {w : ZMod p → ℂ}, Stable ((2:ℝ)^(A*n)) u w →
      ∀ (T : Vec r →ₗ[ℝ] Vec r →ₗ[ℝ] ℝ) (a : ZMod p) (φ : ZMod p →+ ZMod p),
        Block (C*n^2) (C*n)
          (fun x => w (a+φ x) * Gowers.e (T (u (a+φ x)) (u (a+φ x))))

end Cyclic.Orders.NearFour.Exact
end
