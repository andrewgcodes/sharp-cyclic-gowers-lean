import DenomExactBox

/-! Interface for the first half of §8.4. Labels retain both the horizontal
difference and a short-box approximation to the vertical difference. -/
noncomputable section
namespace Cyclic.Short
open Counting Cube Denom.Exact
set_option autoImplicit false

def MixedPartition : Prop := ∀ a : ℕ, ∃ c : ℕ,
  ∀ {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]
    {n L b k : ℕ} {K : ℝ}, 2 ≤ n → 1 ≤ L → L ≤ n → 2 ≤ K → K ≤ 2^L →
    b ≤ n → k ≤ n → ∀ (A : H → Prop) (f g j : H → V)
    (E : H × H → Prop) (P : Fin k → V), len (values f) ≤ 2^n → 1/K^a ≤ pr E →
    (∀ x y, E (x,y) → A x ∧ RBox b P (f x + g y + j (0-x-y))) →
    ∃ (S : H → Prop) (r : ℕ) (Z : Fin r → V) (z : H → Fin r → ℤ)
      (α : Type) (_ : Fintype α) (φ : H × H → α),
      (∀ x, S x → A x) ∧ size H/K^c ≤ num S ∧ r ≤ n^c ∧ size α ≤ K^c * num S ∧
      (∀ x i, (z x i).natAbs ≤ 2^(n^c)) ∧
      (∀ x, S x → RBox (n^c) P (f x - ev Z (z x))) ∧
      ∀ x y u v, S x → S y → S u → S v → φ (x,y) = φ (u,v) →
        x-y = u-v ∧ RBox (n^c) P (f x-f y-(f u-f v))

end Cyclic.Short
end
