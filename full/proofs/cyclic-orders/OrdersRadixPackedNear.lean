import OrdersRadixPackedOrbit

/-! One distance on the original cyclic orbit tests all
sample positions. The same implication holds for the word distance
by monotonicity on this very model. -/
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
variable [NeZero N]


theorem packed_near {R : PeriodicFamily F A t}
    (h : packedGap R v x y ≤ eps ((chainRate 3 (C+A)+L)*n)) :
    PeriodicNear R v L x y :=
  fun i l => (packed_distance R v x y i l).trans h

theorem packed_near_word {R : PeriodicFamily F A t}
    (h : (packedModel R).wordDist ((packedModel R).orbit (packedGenerator R v) x)
      ((packedModel R).orbit (packedGenerator R v) y) ≤ eps ((chainRate 3 (C+A)+L)*n)) :
    PeriodicNear R v L x y :=
  packed_near (R:=R) (v:=v) (x:=x) (y:=y) (((packedModel R).compare_word _ _).1.trans h)

theorem FamilyRows.packed_compare (Q : FamilyRows U C L K H axis S)
    {R : PeriodicFamily Q.family A t}
    (h : packedGap R v x y ≤ eps ((chainRate 3 (C+A)+L)*n))
    (hu : Nil.integral u) (hb : ∀ a, |u a| ≤ (2:ℝ)^n)
    (hs : Nil.integral (t u-tripleCenter s))
    (hx : S (s+v x)) (hy : S (s+v y)) (he : Q.label (s+v x) = Q.label (s+v y)) :
    RowsClose H axis (s+v x) (s+v y) :=
  Q.periodic_compare (packed_near h) hu hb hs hx hy he

#print axioms packed_near
#print axioms packed_near_word
#print axioms FamilyRows.packed_compare

end Cyclic.Orders.Joint.Radix
end
