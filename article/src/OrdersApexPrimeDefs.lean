import OrdersUnitsDefs

/-! A finite menu of polynomial tests on prime groups, charged by
the number of bounded blocks in their presentations. -/
noncomputable section
namespace Cyclic.Orders.Nil.Transfer
open Sharp (eps)
open scoped ComplexConjugate BigOperators
set_option autoImplicit false

def BlocksPrime (s : ℕ) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → ∃ (S : Finset Source) (P : ℕ),
    (∀ T ∈ S, Units.Blocks T.G (C*n^(s-2)) ∧ T.G.step = s-1 ∧
      ∃ L : ℝ, 0 ≤ L ∧ T.G.Decoder 1 L T.F) ∧
      ∀ (p : ℕ) [NeZero p], Nat.Prime p → P ≤ p → ∀ f : ZMod p → ℂ,
        (∀ x, ‖f x‖ ≤ 1) → eps n ≤ Gowers.U s f →
          ∃ T ∈ S, ∃ u : ZMod p → Vec T.d, T.G.Polynomial u ∧
            eps (C*n) ≤ ‖𝔼 x, f x * conj (T.F (u x))‖

end Cyclic.Orders.Nil.Transfer
end
