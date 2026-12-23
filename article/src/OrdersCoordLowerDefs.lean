import OrdersBalanceDefs

/-! Horizontal tests and a sequence of cycles eventually avoiding
each fixed nonzero horizontal character. -/
namespace Cyclic.Orders.Nil.Lower
open Balance
open Sharp (Z)
set_option autoImplicit false
variable {d : ℕ}

def Horizontal (G : Model d) (l : Z d) : Prop :=
  l ≠ 0 ∧ ∀ i, G.w i ≠ 1 → l i = 0

def Free {G : Model d} (u : ∀ p : ℕ, [NeZero p] → Cycle G p) : Prop :=
  ∀ l, Horizontal G l → ∃ P : ℕ, ∀ (p : ℕ) [NeZero p], Nat.Prime p → P ≤ p →
    ¬∃ z : ℤ, Sharp.Vertical.pairing l ((u p).path 1) = z

#print axioms Horizontal
#print axioms Free
end Cyclic.Orders.Nil.Lower
