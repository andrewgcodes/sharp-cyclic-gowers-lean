import SharpGowersPairAverage
import SharpDescentBalance
import SharpShortDegreeOne

/-! Finite-test equidistribution of all ordered models of degree at most three. -/
noncomputable section
namespace Cyclic.Sharp.Balance
open Coord
set_option autoImplicit false

theorem distributed (d : ℕ) (G : Model d) : Distributed G :=
  distributed_induction (fun H h => degree_one H h)
    (fun H h => pure_small H (Or.inl rfl) h)
    (fun H h => pure_small H (Or.inr rfl) h) G

#print axioms distributed
end Cyclic.Sharp.Balance
end
