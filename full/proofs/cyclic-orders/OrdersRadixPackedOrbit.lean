import OrdersRadixPackedLaws

/-! Take one product generator for a given live slope.
The return time is exactly the original cyclic order, regardless
of kernels in the projected slopes. -/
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


def packedTuple (R : PeriodicFamily F A t) (v : ZMod N →+ Point (ZMod p)) :
    ∀ a, Vec (packedWidth R a) :=
  fun a => (R a.1 a.2).generator v

def packedGenerator (R : PeriodicFamily F A t) (v : ZMod N →+ Point (ZMod p)) :=
  clockGenerator (packedFactors R) (by decide : 1 ≤ 3) N (packedTuple R v)

theorem packed_linear (R : PeriodicFamily F A t) (v : ZMod N →+ Point (ZMod p)) :
    (packedModel R).Linear N (packedGenerator R v) :=
  clock_linear (packedFactors R) (by decide : 1 ≤ 3) (g:=packedTuple R v)
    (fun a => (R a.1 a.2).linear v)

omit [NeZero N] in
theorem packed_exact (R : PeriodicFamily F A t) (v : ZMod N →+ Point (ZMod p))
    (q : ℕ) (hq : 0 < q) (hq' : q < N) :
    ¬Nil.integral ((packedModel R).pow (packedGenerator R v) q) :=
  clock_exact (packedFactors R) (by decide : 1 ≤ 3) N (packedTuple R v) q hq hq'

def packedGap (R : PeriodicFamily F A t) (v : ZMod N →+ Point (ZMod p)) (x y : ZMod N) :=
  (packedModel R).dist ((packedModel R).orbit (packedGenerator R v) x)
    ((packedModel R).orbit (packedGenerator R v) y)

theorem packed_distance (R : PeriodicFamily F A t) (v : ZMod N →+ Point (ZMod p))
    (x y : ZMod N) (i : Fin r) (l : Fin (U*n)) :
    (R i l).model.dist ((R i l).atTime v x) ((R i l).atTime v y) ≤ packedGap R v x y :=
  clock_distance (packedFactors R) (by decide : 1 ≤ 3) (packedTuple R v) x y (i,l)

#print axioms packed_linear
#print axioms packed_exact
#print axioms packed_distance

end Cyclic.Orders.Joint.Radix
end
