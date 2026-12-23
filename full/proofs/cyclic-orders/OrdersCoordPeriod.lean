import OrdersCoordLeadTest
import OrdersCoordPair
import OrdersShortReduced

/-! Arithmetic of the leading label under iteration and under
centering a shift. These identities require no hypothesis on p. -/
noncomputable section
namespace Cyclic.Orders.Nil.Balance
open Finset Sharp.Vertical
open Sharp (Z)
open scoped Classical BigOperators
set_option autoImplicit false
variable {d e p j k : ℕ} {G : Model d} {f g : ℤ → ℝ}

namespace Test
variable (L : Test G) (g : Cycle G p)

theorem period_value : ∃ z : ℤ, (p:ℝ) * L.value g.path = z :=
  L.period_value_of_cross L.reduced g

theorem shift_value (h : ℤ) {k : ℕ} (hk : L.k = k+1) (hpos : 1 ≤ k) :
    pairing L.l (lead k (fun n => (g.shift h).path n - g.path n)) = (h:ℝ) * L.value g.path :=
  L.shift_value_of_cross L.reduced g h hk hpos

theorem shift_value_sub (h : ℤ) {k : ℕ} (hk : L.k = k+1) (hpos : 1 ≤ k) :
    pairing L.l (lead k (g.shift h).path) - pairing L.l (lead k g.path) = (h:ℝ) * L.value g.path := by
  rw [← map_sub,← lead_sub]
  exact L.shift_value g h hk hpos

theorem value_centered_shift (h : ℤ) :
    L.value (g.shift h).path = L.value g.path := by
  exact L.paired_eq (fun i hi => g.shift_lead h L.k i hi)

#print axioms period_value
#print axioms shift_value
#print axioms shift_value_sub
#print axioms value_centered_shift
end Test
end Cyclic.Orders.Nil.Balance
