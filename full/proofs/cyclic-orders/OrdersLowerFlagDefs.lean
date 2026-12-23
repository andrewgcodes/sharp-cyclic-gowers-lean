import OrdersFlagDefs

/-! Stable predictor enlargement and the all-order skew conclusion.
The common denominator bound, outer radius and retained density are
fixed before the precision of the first slot is specified. -/
noncomputable section
namespace Cyclic.Orders.Flag
open NearFour NearFour.Exact Gowers
open Sharp (eps)
set_option autoImplicit false

def Augment (r : ℕ) : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∃ C : ℕ, A ≤ C ∧ ∀ t : ℕ, 2 ≤ t → ∃ R : ℕ,
    ∀ {p m d : ℕ} [Fact (Nat.Prime p)], R ≤ p →
    ∀ {f : ZMod p → ℂ} {γ : Fin m → ZMod p} {χ : Fin d → ZMod p} {Z : ZMod p → Vec m}
      {T : Tensor r m} {s : X p r} {E : X p r → Prop} {ξ : X p r → ZMod p},
      Packet (A*t^2) f γ χ Z T s E ξ →
      ∃ m' : ℕ, ∃ (γ' : Fin m' → ZMod p) (Z' : ZMod p → Vec m') (T' : Tensor r m'),
        Packet (C*t^2) f γ' χ Z' T' s E ξ ∧ StableGrid (C*t^2) Z'

def Hall (r : ℕ) : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∃ C : ℕ, 1 ≤ C ∧ ∀ D : ℕ, 1 ≤ D → ∃ F : ℕ, 1 ≤ F ∧
    ∀ t : ℕ, 2 ≤ t → ∀ {p m d : ℕ} [NeZero p] {f : ZMod p → ℂ}
      {γ : Fin m → ZMod p} {χ : Fin d → ZMod p} {Z : ZMod p → Vec m}
      {T : Tensor r m} {s : X p r} {E : X p r → Prop} {ξ : X p r → ZMod p},
      Bdd f → d ≤ A*t^(r+1) → Packet (A*t^2) f γ χ Z T s E ξ → StableGrid (A*t^2) Z →
      ∃ q : ℕ, 1 ≤ q ∧ q ≤ 2^(C*t^2) ∧ ∃ E' : X p r → Prop,
        (∀ h, E' h → E h) ∧ eps (C*t^2) ≤ Cube.pr E' ∧
        ∀ h, E' h → ∀ i l x z,
          smallActive γ χ (eps (F*t^(r+1))) l → smallActive γ χ (eps (C*t^2)) x →
          (∀ j, z j = edge Z (s j) (h j) ∨ smallActive γ χ (eps (C*t^2)) (z j)) →
          ∃ a : ℤ, |(q:ℝ) * skew T i l x z - a| ≤ eps (D*t^(r+1))

end Cyclic.Orders.Flag
end
