import OrdersRadixPairCurve

/-! The same cumulative powers apply after taking the array
of every pair block. Neither the dimension nor the top layer pays
a factor for the number of sites in the box. -/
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
open ArrayLift (array_curve Uniform layerCost chainRate)
variable {m A L K : ℕ} {t : ℤ × Sample m → Vec 3} {F : PairFamily p U C n axis}


def curveLayer (R : FamilyCurve F A t) (h : ℕ) :=
  ∑ i, ∑ l, Fintype.card (Layer (R i l).model.w h)

theorem curve_size (R : FamilyCurve F A t) :
    (∑ i, ∑ l, (R i l).dim) ≤ r*U*layerCost 3 (C+A)*n^3 :=
  count_blocks (k:=2) (f:=fun i l => (R i l).dim) (fun i l => (R i l).size)

theorem curve_above (R : FamilyCurve F A t) {h : ℕ} (hh : 3 < h) :
    curveLayer R h = 0 := by
  unfold curveLayer
  refine sum_eq_zero fun i _ => sum_eq_zero fun l _ => ?_
  apply Fintype.card_eq_zero_iff.mpr
  refine ⟨fun b => ?_⟩
  exact hh.not_ge (b.property.trans (((R i l).model.degree b.val).trans_eq (R i l).step))

theorem curve_layer (R : FamilyCurve F A t) {h : ℕ} (hh : 1 ≤ h) :
    curveLayer R h ≤ r*U*layerCost 3 (C+A)*n^(4-h) := by
  by_cases hs : h ≤ 3
  · rw [show 4-h = (3-h)+1 by omega]
    exact count_blocks (f:=fun i l => Fintype.card (Layer (R i l).model.w h))
      (fun i l => (R i l).layers h hh hs)
  rw [curve_above R (by omega : 3 < h)]
  exact Nat.zero_le _

#print axioms curve_size
#print axioms curve_above
#print axioms curve_layer

end Cyclic.Orders.Joint.Radix
end
