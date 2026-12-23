import OrdersScaleChart

/-! Only the initial scalar in the endpoint comparison is tied
to the first density bound. Later comparisons at lower densities
use shorter progressions in the same chart and incur a polynomial
change of the side estimates. -/
noncomputable section
namespace Cyclic.Orders.Joint.Chart
open Finset NearFour
open NearFour.ShortGrid (col stride radius stride_pos stride_upper combine Coeff graph)
open Sharp (eps)
open Rectify (Within inner)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p r n K C B : ℕ} {b : Fin r → Vec r}
variable [NeZero p] {Z : ZMod p → Vec r}
namespace Data
variable (A : Data n K C Z)

lemma flexible_size (hB : 2 ≤ B) (hC : B^7 ≤ C) (hn : 2^n ≤ B) (hz : Lifts n Z)
    (x : ZMod p) : Within (extent B C A.axis) (A.fine x) := by
  intro i
  by_cases he : ‖A.axis i‖ ≤ radius C
  · apply scalar_bound hB hC hn (A.pos i) _ he
    rw [fine,A.parts.readout,ShortGrid.mask_apply,if_pos he]
    exact ShortGrid.dual_bound hz A.cost i x
  have hh : A.fine x i = 0 := by
    apply Int.cast_injective (α:=ℝ)
    rw [fine,A.parts.readout,ShortGrid.mask_apply,if_neg he,Int.cast_zero]
  simp [hh]

def later (hB : 2 ≤ B) (hC : B^7 ≤ C) (hn : 2^n ≤ B) (hz : Lifts n Z) :
    Data n B C Z where
  χ := A.χ
  graph_lift := A.graph_lift
  axis := A.axis
  move := A.move
  step := A.step
  dual := A.dual
  coord := A.coord
  spanning := A.spanning
  pos := A.pos
  cost := A.cost
  basis := A.basis
  parts := ⟨A.fine,A.coarse,A.parts.large,A.flexible_size hB hC hn hz,
    A.parts.regular,A.parts.readout,A.parts.long,A.parts.eq⟩

theorem later_eq (hB : 2 ≤ B) (hC : B^7 ≤ C) (hn : 2^n ≤ B) (hz : Lifts n Z) :
    let Y := A.later hB hC hn hz
    Y.fine = A.fine ∧ Y.coarse = A.coarse ∧ Y.vec = A.vec ∧ Y.clock = A.clock ∧
      Y.trim = A.trim :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

#print axioms later_eq
end Data
end Cyclic.Orders.Joint.Chart
end
