import LinkQuadratic
import LinkDiagonal
import CoordFibre
import ShortSample
import GowersPrime
import ControlPeriodTransfer

/-!
# The cyclic inverse theorem for the fourth Gowers norm

All exponents precede the group order, threshold, and input data. The
prime threshold is consumed by finite cyclic transfer. The final test has
a periodic linear orbit, both height bounds at most two and the sum of
its supremum and Lipschitz bounds at most one.
-/
noncomputable section
namespace Cyclic
open Coord Gowers Gowers.Glue
set_option autoImplicit false

theorem sampling_geometry : GeometryInput (@Fibre.Distance) (@Test) where
  mono := fun h hle => h.mono hle
  descriptor := Fibre.descriptor quadratic_agreement
  partitions := by
    intro p k B _ ε hB hε
    exact Sampling.partitions hB hε
  realizes := by
    intro p d B m _ L hB hd hm hL hL'
    exact Sampling.realizes hB hd hm hL hL'

theorem prime_inverse : PrimeConclusion (@Test) :=
  prime sampling_geometry diagonal_input

/-- Theorem 1.1 in ordered second-kind coordinates. -/
theorem inverse :
    ∃ C : ℕ, ∀ (N : ℕ) [NeZero N] (δ : ℝ), 0 < δ → δ ≤ 1 →
      ∀ (f : ZMod N → ℂ), (∀ x, ‖f x‖ ≤ 1) → δ ≤ Gowers.U 4 f →
        ∃ D : ℕ, (D : ℝ) ≤ C * (Real.logb 2 (2/δ))^C ∧
          Coord.Target D ((δ/2)^C) f :=
  Control.Period.inverse_of_prime prime_inverse

#print axioms sampling_geometry
#print axioms prime_inverse
#print axioms inverse
end Cyclic
