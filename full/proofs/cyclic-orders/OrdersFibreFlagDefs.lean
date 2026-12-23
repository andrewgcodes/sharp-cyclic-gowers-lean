import OrdersFibreExactFourKernelDefs

/-! Divided shifts for the single-graph argument. The input size
is O(t^(r+1)) and the expanded ordinary list has size O(t^(2*r)). -/
noncomputable section
namespace Cyclic.Orders.Flag
open Finset Gowers
open NearFour.Exact (Kernel Bohr InBox center)
open Sharp (eps)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p d n r L A C t : ℕ}

def NarrowAt (r A C : ℕ) : Prop :=
  ∀ {p t d Q : ℕ} [Fact (Nat.Prime p)], 2 ≤ t → 0 < Q → Q < p →
    Q ≤ 2^(A*t^2) → d ≤ A*t^(r+1) → ∀ U : Fin d → ZMod p,
    ∃ (e : ℕ) (V : Fin e → ZMod p) (w : ZMod p → ℝ),
      e ≤ C*t^(2*r) ∧ Kernel V (C*t^2) (C^2*t^2) w ∧
      ∀ y, Bohr V (eps (C*t^2)) y → Bohr U (eps (A*t^2)) y ∧
        ∃ u : ZMod p, Bohr U (eps (A*t^(r+1))) u ∧ y = Q • u ∧
          ∀ i, center (U i*y) = (Q:ℝ) * center (U i*u)

end Cyclic.Orders.Flag
end
