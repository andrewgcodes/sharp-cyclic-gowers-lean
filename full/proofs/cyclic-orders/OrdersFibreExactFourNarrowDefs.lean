import OrdersFibreExactFourKernelDefs

/-! A list enlarged by a chain of radix powers. Its length is on the
t^12 scale and the support keeps the original t^8 bit scale. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Finset Gowers
open Sharp (eps)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p d : ℕ}

def NarrowAt (A C : ℕ) : Prop :=
  ∀ {p t d Q : ℕ} [Fact (Nat.Prime p)], 2 ≤ t → 0 < Q → Q < p →
    Q ≤ 2^(A*t^8) → d ≤ A*t^10 → ∀ U : Fin d → ZMod p,
    ∃ (e : ℕ) (V : Fin e → ZMod p) (w : ZMod p → ℝ),
      e ≤ C*t^12 ∧ Kernel V (C*t^8) (C^2*t^8) w ∧
      ∀ y, Bohr V (eps (C*t^8)) y → Bohr U (eps (A*t^8)) y ∧
        ∃ u : ZMod p, Bohr U (eps (A*t^10)) u ∧ y = Q • u ∧
          ∀ i, center (U i*y) = (Q:ℝ) * center (U i*u)

end Cyclic.Orders.NearFour.Exact
end
