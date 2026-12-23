import SharpGowersFirst
import SharpGowersSecond
import SharpNetwork

/-!
Finite-grid selection for the torus arguments. The first-derivative
statement also applies when the shift map has a large kernel.
-/
namespace Cyclic.Sharp.Select

theorem first_unconditional : First := first weighted

#print axioms first_unconditional
#print axioms second
end Cyclic.Sharp.Select
