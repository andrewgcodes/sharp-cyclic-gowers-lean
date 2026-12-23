import OrdersBracketNearFourDefs
import OrdersReturnNearFourWord

/-! Long coordinates have bounded integral digits. Short coordinates
are exact linear functions of Y, with a common multiplier for all
requested short words at any one partition. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open Finset
open Sharp (eps)
open scoped Classical
set_option autoImplicit false
variable {p r n A B : ℕ}

structure GridSplit [NeZero p] (A B : ℕ) (Y : ZMod p → Vec r) where
  T : ZMod p → Fin r → ℤ
  δ : ZMod p → Fin r → ℤ
  U : (Fin r → ℤ) →+ Vec r
  β : Fin r → Vec r
  ℓ : Vec r →ₗ[ℝ] Vec r
  M : Fin r → ℕ
  bound : ∀ x i, |T x i| ≤ (2:ℤ)^B
  regular : Regular B T
  lin : ∀ x i, (δ x i:ℝ) = ℓ (Y x) i
  pos : ∀ i, 1 ≤ M i
  short : ∀ x i, |δ x i| ≤ (M i:ℤ)
  decomp : ∀ x, Y x = U (T x) + ∑ i, δ x i • β i
  generate : ∀ {I : Type} (tag : ZMod p → I), (Cube.values tag).card ≤ 2^A →
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ 2^B ∧ ∀ H : ℕ, 1 ≤ H → ∀ z : Fin r → ℤ,
      (∀ i, |z i| ≤ (H:ℤ)*M i) → ∃ R : Formal (ZMod p),
        R.Valid tag ∧ R.length ≤ H*2^B ∧ R.eval Y = q • ∑ i, z i • β i

def ShortLattice : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → ∀ {p r : ℕ}
    [Fact (Nat.Prime p)] {Y : ZMod p → Vec r}, Lifts (A*n) Y → StableGrid (A*n) Y →
      Nonempty (GridSplit (A*n) (C*n) Y)

end Cyclic.Orders.NearFour
end
