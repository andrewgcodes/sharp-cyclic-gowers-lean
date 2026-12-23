import OrdersRadixPeriodicDistance

/-! Count all transported blocks before choosing a cyclic slope.
The largest three cumulative layers stay cubic, quadratic and linear
in the scale, and every higher layer is empty. -/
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
open ArrayLift (Depth Filtered fullGrading)
variable {N m : ℕ} {F : PairFamily p U C n axis} {v : ZMod N →+ Point (ZMod p)}
  {i : Fin r} {l : Fin (U*n)}
open ArrayLift (layerCost chainRate periodic_array Transport Observes)
variable {A : ℕ} {t : Sample m → Vec 3}
variable {u : Sample m} {s : Point (ZMod p)} {x y : ZMod N} {K L : ℕ}


def periodicLayer (R : PeriodicFamily F A t) (h : ℕ) :=
  ∑ i, ∑ l, Fintype.card (Layer (R i l).model.w h)

theorem periodic_size (R : PeriodicFamily F A t) :
    (∑ i, ∑ l, (R i l).dim) ≤ r*U*layerCost 3 (C+A)*n^3 :=
  count_blocks (k:=2) (f:=fun i l => (R i l).dim) (fun i l => (R i l).size)

theorem periodic_above (R : PeriodicFamily F A t) {h : ℕ} (hh : 3 < h) :
    periodicLayer R h = 0 := by
  unfold periodicLayer
  refine sum_eq_zero fun i _ => sum_eq_zero fun l _ => ?_
  apply Fintype.card_eq_zero_iff.mpr
  refine ⟨fun b => ?_⟩
  exact hh.not_ge (b.property.trans (((R i l).model.degree b.val).trans_eq (R i l).step))

theorem periodic_layer (R : PeriodicFamily F A t) {h : ℕ} (hh : 1 ≤ h) :
    periodicLayer R h ≤ r*U*layerCost 3 (C+A)*n^(4-h) := by
  by_cases hs : h ≤ 3
  · rw [show 4-h = (3-h)+1 by omega]
    exact count_blocks (f:=fun i l => Fintype.card (Layer (R i l).model.w h))
      (fun i l => (R i l).layers h hh hs)
  rw [periodic_above R (by omega : 3 < h)]
  exact Nat.zero_le _

#print axioms periodic_size
#print axioms periodic_above
#print axioms periodic_layer

end Cyclic.Orders.Joint.Radix
end
