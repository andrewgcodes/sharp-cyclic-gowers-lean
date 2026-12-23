import U3CoordDefs
import U3DenomDefs

/-! A common periodic Heisenberg orbit for the family of guessed frequencies. -/
noncomputable section
namespace Cyclic.U3.Guess
open Finset
open scoped BigOperators
set_option autoImplicit false

def Common {p : ℕ} [NeZero p] {ι : Type} (m : ℕ) (B : ι → ZMod p → ZMod p → ℂ) : Prop :=
  ∀ (a₀ a₁ y₀ y₁ : ZMod p), ∃ d ≤ m, ∃ g : H d, H.Linear p g ∧
    ∃ F : ι → H d → ℂ, (∀ i, H.Decoder 1 (2^m) (F i)) ∧
      ∀ i t, F i (H.orbit g t) = B i (a₀+t*a₁) (y₀+t*y₁)

def Family {p d : ℕ} [NeZero p] (m : ℕ) (D : Finset (ZMod p)) (v : ZMod p → Fin d → ℤ)
    (ξ : ZMod p → ZMod p) : Prop :=
  ∃ (B : (Fin d → ℤ) → ZMod p → ZMod p → ℂ) (h : ZMod p → ℝ),
    (∀ i a y, ‖B i a y‖ ≤ 1) ∧
    (∀ a ∈ D, ∀ y, B (v a) a y = (h y : ℂ) * Gowers.chi (ξ a) y) ∧
    1/2^m ≤ (𝔼 y, h y) ∧ Common m B

def Statement : Prop :=
  ∀ a : ℕ, ∃ (b : ℕ) (θ : ℕ → ℕ), ∀ {n p d : ℕ} [NeZero p],
    2 ≤ n → p.Prime → θ n < p → d ≤ a*n →
    ∀ (D : Finset (ZMod p)) (ξ : ZMod p → ZMod p) (v : ZMod p → Fin d → ℤ)
      (C : ℝ) (α β : Fin d → ℝ) (s : Fin d → ℤ) (lo : Fin d → ℝ),
    (∀ x ∈ D, ∀ i, (v x i).natAbs ≤ 2^n) →
    (∀ x ∈ D, ∀ i, Int.fract (Denom.affine β s x i) ∈ Set.Ico (lo i) (lo i+1/4)) →
    (∀ x ∈ D, ((ξ x).val : ℝ)/p =
      C + ∑ i, α i * (Int.fract (Denom.affine β s x i) + (v x i:ℝ))) →
    Family (b*n) D v ξ

end Cyclic.U3.Guess
