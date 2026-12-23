import OrdersNearFourSlopeDefs

/-! Simultaneous arithmetic control of the axis words and their
conversion to a separate affine formula for each matched difference. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Slope
open Sharp (eps)
open Denom.Exact (IBox)
open scoped Classical BigOperators
set_option autoImplicit false

def Words : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → ∃ R : ℕ,
    ∀ {p : ℕ} [Fact (Nat.Prime p)], R ≤ p → ∀ {r m s : ℕ},
    r ≤ 2^(A*n) → m ≤ 2^(A*n) →
    ∀ (U : Vec r) (M : Fin m → ℕ), (∀ i, 1 ≤ M i) →
    ∀ (S : ZMod p → Prop) (h : ZMod p → Fin m → ℕ → ℝ),
      (∀ a, S a → ∀ i, h a i 0 = 0) →
      (∀ a, S a → ∀ i u v, u+v ≤ M i →
        IBox (A*n) U (h a i u + h a i v - h a i (u+v))) →
      eps (A*n) ≤ Cube.pr (fun q => Quad S q ∧
        ∀ i j, j ≤ M i → IBox (A*n) U (alt4 h q i j)) →
      ∀ (D : ℕ), 1 ≤ D → ∀ (F : ZMod p → ZMod p → ℝ)
        (Y₀ : ZMod p → Vec s) (B : Vec s →ₗ[ℝ] Vec m) (E : ZMod p → ZMod p → ZMod p → Prop),
      (∀ a, S a → ∀ x y, E a x y → ∃ l : Fin m → ℤ,
        (∀ i, (l i).natAbs ≤ M i) ∧ (∀ i, (l i:ℝ) = B (Y₀ x - Y₀ y) i) ∧
        IBox (A*n) U ((D:ℝ) * (F a x - F a y) -
          ∑ i, (l i).sign • h a i (l i).natAbs)) →
      ∃ T : ZMod p → Prop, (∀ a, T a → S a) ∧ eps (C*n) ≤ Cube.pr T ∧
      ∃ d : ℕ, ∃ Z : ZMod p → Vec d, Lifts (C*n) Z ∧
      ∃ (U' : Vec r) (P : BiAffine d s) (Q : Fin r → BiAffine d s),
      ∀ a, T a → ∀ x y, E a x y → ∃ e : Vec r, (∀ j, |e j| ≤ (2:ℝ)^(C*n)) ∧
        (∀ j, ∃ z : ℤ, e j - (Q j).eval (Z a) (Y₀ x - Y₀ y) = z) ∧
        F a x - F a y = P.eval (Z a) (Y₀ x - Y₀ y) + ∑ j, U' j * e j

end Cyclic.Orders.NearFour.Slope
end
