import SharpBalanceDefs

noncomputable section
namespace Cyclic.Sharp.Balance
open Coord Finset
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false

def energy {p : ℕ} [NeZero p] (f s : ZMod p → ℂ) : ℝ := 𝔼 x, ‖f x - s x‖^2

end Cyclic.Sharp.Balance
end
