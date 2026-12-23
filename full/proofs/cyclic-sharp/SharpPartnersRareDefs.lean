import SharpBalanceDefs
import SharpCoordExtDefs

noncomputable section
namespace Cyclic.Sharp.Balance
open Coord Vertical
open scoped Classical BigOperators
set_option autoImplicit false

variable {d e p : ℕ} {G : Model d} {H : Model e}

def firstValue (G : Model d) (k : Z (count G 1)) (l : Z (count G 2))
    (g : Cycle G p) (h : ℤ) : ℝ :=
  let a := part G 1 (lead 1 g.path)
  let c := part G 2 (lead 2 g.path)
  pairing k a + pairing l ((h:ℝ) • c - C G (Ext.rep (Ext.torus ((h:ℝ) • a))) a
    - C G a (realZ (Ext.floorTuple ((h:ℝ) • a))))

def secondValue (G : Model d) (l : Z (count G 2)) (μ : Z (count G 3))
    (g : Cycle G p) (h : ℤ) : ℝ :=
  pairing l (part G 2 (lead 2 g.path)) + (h:ℝ) * pairing μ (part G 3 (lead 3 g.path))

/-- A test on the paired cycle depends either on the horizontal
displacement or on the two leading higher-layer coefficients.
The labels are independent of the period, the cycle and the shift. -/
def PairFormula (G : Model d) (H : Model e)
    (ι : ∀ {p : ℕ}, Cycle G p → ℤ → Cycle H p) : Prop :=
  ∀ L : Test H,
    (∃ (k : Z (count G 1)) (l : Z (count G 2)), (k ≠ 0 ∨ l ≠ 0) ∧
      ∀ {p : ℕ} (g : Cycle G p) (h : ℤ), L.value (ι g h).path = firstValue G k l g h) ∨
    (∃ (l : Z (count G 2)) (μ : Z (count G 3)), (l ≠ 0 ∨ μ ≠ 0) ∧
      (∀ a b, pairing l (C G a b) = 0) ∧ (∀ a x, pairing μ (D G a x) = 0) ∧
      ∀ {p : ℕ} (g : Cycle G p) (h : ℤ), L.value (ι g h).path = secondValue G l μ g h)

end Cyclic.Sharp.Balance
end
