import OrdersRadixPackedWidth

/-! The common model has step three, both unit heights and
the same algebraic properties required for further array lifts.
The model is independent of the cyclic period and slope. -/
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


theorem packed_step (R : PeriodicFamily F A t) : (packedModel R).step = 3 :=
  clock_step (packedFactors R) (by decide : 1 ≤ 3) (fun a => (R a.1 a.2).step)

theorem packed_heights (R : PeriodicFamily F A t) :
    (packedModel R).Rationality 1 ∧ (packedModel R).PresentationHeight 1 :=
  clock_heights (packedFactors R) (by decide : 1 ≤ 3)
    (fun a => (R a.1 a.2).rationality) (fun a => (R a.1 a.2).height)

theorem packed_realized (R : PeriodicFamily F A t) : (packedModel R).Realized :=
  Model.realized _ (packed_heights R).1 (packed_heights R).2

theorem packed_integer (R : PeriodicFamily F A t) : IntegerLaw (packedModel R) :=
  clock_integer (packedFactors R) (by decide : 1 ≤ 3) (fun a => (R a.1 a.2).integer)

theorem packed_signed (R : PeriodicFamily F A t) : SignedAxes (packedModel R) :=
  clock_signed (packedFactors R) (by decide : 1 ≤ 3) (fun a => (R a.1 a.2).signed)

#print axioms packed_step
#print axioms packed_heights
#print axioms packed_realized
#print axioms packed_integer
#print axioms packed_signed

end Cyclic.Orders.Joint.Radix
end
