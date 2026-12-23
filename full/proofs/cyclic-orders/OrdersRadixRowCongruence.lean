import OrdersRadixRowCut

/-! An equality modulo integers on the successful set supplies
all the row splits at once. A clearance assumption is needed only
for comparing two lifts, never for the exact reconstruction. -/
noncomputable section
namespace Cyclic.Orders.Joint.Radix
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
open Nil (Vec Model)
open ArrayLift (IntegerLaw SignedAxes Layer profile JointPoly JointFamily Sample jointGrading)
open Response (Point)
open Sharp (eps)
open Cube (pr)
open NearFour.Sweep (Seed)
variable {p P a r U C B n j : ℕ} {axis : Fin r → Fin 3} {width : Fin r → ℕ}
  {M : Measurements p P width} {z : Seed P} {H : Fin r → Table p n}
  {D E S : Point (ZMod p) → Prop}
open NearFour.Exact.Pivot (signed signed_bound recombine)
variable {K L : ℕ} {x y : Point (ZMod p)}
variable {Λ : Type} {label : Point (ZMod p) → Λ}
open ArrayLift (Whole)
variable {f : Point (ZMod p) → Row H → ℝ} {c : Λ → Row H → ℝ}


def RowCongruence (H : Fin r → Table p n) (axis : Fin r → Fin 3)
    (S : Point (ZMod p) → Prop) (label : Point (ZMod p) → Λ)
    (f : Point (ZMod p) → Row H → ℝ) (c : Λ → Row H → ℝ) :=
  ∀ x, S x → ∀ j, Whole (rowVal H axis x j - (f x j + c (label x) j))

def RowCongruence.split (h : RowCongruence H axis S label f c) (a : Row H → ℝ)
    (ha : ∀ j, |a j| ≤ 1) : RowSplit H axis S label where
  lift x j := rowCut (a j) (f x j)
  correction u j := c u j - round (c u j)
  integer x j := rowCarry (rowVal H axis x j) (f x j) (c (label x) j) (a j)
  lift_bound x _ j := rowCut_bound (ha j) (f x j)
  correction_bound u j := abs_sub_round (c u j)
  equation x hx j := rowCut_eq (h x hx j) (a j)

def ClearAt (a u ε : ℝ) := ε ≤ rowCut a u - a ∧ rowCut a u - a ≤ 1-ε

theorem RowCongruence.digits_equal (h : RowCongruence H axis S label f c)
    (a : Row H → ℝ) (ha : ∀ j, |a j| ≤ 1) {ε : ℝ} (hε : ε ≤ 1/4)
    (hx : S x) (hy : S y) (he : label x = label y) (hc : RowsClose H axis x y)
    (hclear : ∀ j, ClearAt (a j) (f x j) ε) (hf : ∀ j, |f x j - f y j| < ε) :
    (h.split a ha).digits x = (h.split a ha).digits y := by
  apply RowSplit.digits_equal _ hx hy he hc
  intro j
  change |rowCut (a j) (f x j) - rowCut (a j) (f y j)| ≤ 1/4
  rw [rowCut_small (hf j) (hclear j).1 (hclear j).2]
  exact (hf j).le.trans hε

#print axioms RowCongruence.split
#print axioms RowCongruence.digits_equal

end Cyclic.Orders.Joint.Radix
end
