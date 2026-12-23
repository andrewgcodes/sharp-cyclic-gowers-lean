import SharpDescentSignalCube
import SharpShortWindow

/-! Lower bound for the actual cyclic signal, independent of the
period and of the choice of polynomial cycle. -/
noncomputable section
namespace Cyclic.Sharp.Obstruction
open Coord Balance
set_option autoImplicit false

variable {p r : ℕ} [NeZero p]

theorem signal_lower (hp : Odd p) (u : Cycle (model r) p) :
    (1/4:ℝ)^r ≤ Gowers.U 4 (signal r u) :=
  signal_lower_of_window window_statement hp u

theorem signal_eps (hp : Odd p) (u : Cycle (model r) p) :
    eps (2*r) ≤ Gowers.U 4 (signal r u) := by
  simpa only [eps,pow_mul,div_pow,one_pow,show (2:ℝ)^2 = 4 by norm_num] using signal_lower hp u

#print axioms signal_lower
#print axioms signal_eps

end Cyclic.Sharp.Obstruction
