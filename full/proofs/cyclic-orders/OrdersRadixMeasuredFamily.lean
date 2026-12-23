import OrdersRadixPairFamily

/-! Retain exactly the models that produced the successful readings.
The pair distance on a centered triple agrees with the distance
used by the sampling comparison. -/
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


variable [NeZero P] [NeZero p]

def measuredFamily (R : M.Blocks a U B n j z) (hR : Accounted R) (axis : Fin r → Fin 3) :
    PairFamily p U (blockCost a r B) n axis where
  dim i l := ((R i).block l).dim
  model i l := ((R i).block l).model
  step i l := ((R i).block l).step
  realized i l := ((R i).block l).realized
  rationality i l := ((R i).block l).rationality
  height i l := ((R i).block l).height
  integer i l := ((R i).block l).integer
  signed i l := ((R i).block l).signed
  layers i l := ((R i).block l).layers
  point i l := pairChart ((R i).block l) (axis i)
  grade := fun {_} G i l t ht => pair_grade G ((R i).block l) (axis i) (t:=t) ht
  zero i l := pair_zero ((R i).block l) (axis i)
  add i l := pair_left ((R i).block l) (axis i)
  wrap i l _ _ h := pair_wrap ((R i).block l) (axis i) h
  kernel i l := pair_kernel ((R i).block l) (axis i)
  size := hR.1
  total := hR.2.1
  above := hR.2.2

theorem measured_near (R : M.Blocks a U B n j z) (hR : Accounted R)
    (axis : Fin r → Fin 3) (s t : Point (ZMod p)) :
    (measuredFamily R hR axis).Near (eps (spatialRate a r B*n)) s t ↔
      BlocksNear R axis s t := by
  unfold BlocksNear
  simp only [pair_distance]
  rfl

#print axioms measuredFamily
#print axioms measured_near

end Cyclic.Orders.Joint.Radix
end
