import OrdersGowersNormalizeDyadic
import OrdersControlQuant

/-! The normalized cyclic bound follows from the prime estimate and
normalization at the next lower filtration degree. -/
namespace Cyclic.Orders
set_option autoImplicit false

theorem normalized_of_prime {r : ℕ} (hr : 1 ≤ r)
    (hp : Fibre.Prime (r+2) (@Fibre.Test (r+1)))
    (hn : Nil.Normalize (r+1)) : Goal.Normalized (r+2) :=
  normalized_of_quant hr hp hn (Nil.Period.quant_pull_poly (r+1) (Nat.succ_pos _))

#print axioms normalized_of_prime
end Cyclic.Orders
