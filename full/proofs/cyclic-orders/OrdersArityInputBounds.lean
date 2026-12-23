import OrdersArityPrivateTest

/-! The incoming logarithmic scale fixes both
the gain and the maximum log list size. Rectangle formation
does not depend on the size of the prime cycle. -/
noncomputable section
namespace Cyclic.Orders.Joint.Arity
open Gowers Finset
open Cyclic.Orders.Flag (X avg der corner Word)
open Cyclic.Orders.Flag.Removal (phaseDiff)
open Sharp (eps)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p r : ℕ} [Fact (Nat.Prime p)] {f : ZMod p → ℂ}
variable {d : ℕ} {η : ℝ}
variable {n m : ℕ} {F : ZMod p → ℝ} {E : X p (d+1) → Prop}
    {ξ : X p (d+1) → ZMod p}
open Cyclic.Orders.Flag.Removal (masked)
variable {I : Type}


def initialRate (d A : ℕ) := (Spectrum.cost d + (A+4)*2)*2^(d+1)

lemma initial_bound (d A : ℕ) (hn : 1 ≤ n) :
    (Spectrum.cost d*n+(A*n+4)*2)*2^(d+1) ≤ initialRate d A*n := by
  rw [initialRate,mul_right_comm (Spectrum.cost d + (A+4)*2)]
  apply Nat.mul_le_mul_right
  rw [add_mul (Spectrum.cost d),mul_right_comm (A+4),add_mul A 4]
  omega

lemma index_bound (d A n : ℕ) :
    A*n^2*2^(d+1) = (A*2^(d+1))*n^2 := mul_right_comm _ _ _

lemma private_bdd (A : I → X p r → ZMod p → ℂ) (ha : ∀ i h, Bdd (A i h))
    (a : X p r → I) (j : ℕ) (b : ZMod p) (c : X p r) :
    Bdd (privateTest A a j b c) :=
  fun v => corner_bdd A ha j b c (cornerIndex a c (Fin.tail v)) v

#print axioms initial_bound
#print axioms index_bound
#print axioms private_bdd

end Cyclic.Orders.Joint.Arity
end
