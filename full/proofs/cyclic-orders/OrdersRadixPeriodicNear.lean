import OrdersRadixPeriodicFamily

/-! A single distance test on the cyclic orbits implies the
comparison on the original translated triples. The low positions
have no restrictions beyond the stated lifts and successful set. -/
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


def PeriodicNear [NeZero N] (R : PeriodicFamily F A t)
    (v : ZMod N →+ Point (ZMod p)) (L : ℕ) (x y : ZMod N) :=
  ∀ i l, (R i l).model.dist ((R i l).atTime v x) ((R i l).atTime v y) ≤
    eps ((chainRate 3 (C+A) + L)*n)

theorem near_of_periodic [NeZero N] {R : PeriodicFamily F A t}
    (h : PeriodicNear R v L x y)
    (hu : Nil.integral u) (hb : ∀ a, |u a| ≤ (2:ℝ)^n)
    (hs : Nil.integral (t u-tripleCenter s)) :
    F.Near (eps (L*n)) (s+v x) (s+v y) := by
  intro i l
  refine ((R i l).distance v hu hb hs x y).2.trans ?_
  exact (mul_le_mul_of_nonneg_left (h i l) (by positivity)).trans_eq
    (cancel_scale (chainRate 3 (C+A)) L n)

theorem FamilyRows.periodic_compare [NeZero N] (Q : FamilyRows U C L K H axis S)
    {R : PeriodicFamily Q.family A t} (h : PeriodicNear R v L x y)
    (hu : Nil.integral u) (hb : ∀ a, |u a| ≤ (2:ℝ)^n)
    (hs : Nil.integral (t u-tripleCenter s))
    (hx : S (s+v x)) (hy : S (s+v y)) (he : Q.label (s+v x) = Q.label (s+v y)) :
    RowsClose H axis (s+v x) (s+v y) :=
  Q.compare _ _ hx hy he (near_of_periodic h hu hb hs)

#print axioms near_of_periodic
#print axioms FamilyRows.periodic_compare

end Cyclic.Orders.Joint.Radix
end
