import OrdersRadixPeriodicBlock

/-! The transported generator has exactly the old projected
kernel. At every allowed site its observation is in the coset
of the original physical pair translated by that site. -/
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


def PeriodicBlock.generator (R : PeriodicBlock F A t i l) (v : ZMod N →+ Point (ZMod p)) :=
  R.embed (F.slope v i l)

theorem PeriodicBlock.linear (R : PeriodicBlock F A t i l) (v : ZMod N →+ Point (ZMod p)) :
    R.model.Linear N (R.generator v) :=
  (R.transport.linear_iff _ _).mpr (F.linear v i l)

theorem PeriodicBlock.returns (R : PeriodicBlock F A t i l) (v : ZMod N →+ Point (ZMod p))
    (q : ℕ) : Nil.integral (R.model.pow (R.generator v) q) ↔
      pairProjection p (axis i) (v q) = 0 := by
  rw [PeriodicBlock.generator,← R.transport.pow,R.transport.integral,F.returns]

theorem PeriodicBlock.site [NeZero N] (R : PeriodicBlock F A t i l)
    (v : ZMod N →+ Point (ZMod p)) {u : Sample m} {s : Point (ZMod p)}
    (hu : Nil.integral u) (hb : ∀ a, |u a| ≤ (2:ℝ)^n)
    (hs : Nil.integral (t u-tripleCenter s)) (x : ZMod N) :
    (F.model i l).EquivMod (F.point i l (tripleCenter (s + v x)))
      (R.read u (R.model.orbit (R.generator v) x)) := by
  rw [PeriodicBlock.generator,← R.transport.orbit]
  exact (F.translate v i l x hs).trans ((R.observes u hu hb).1 _)

#print axioms PeriodicBlock.linear
#print axioms PeriodicBlock.returns
#print axioms PeriodicBlock.site

end Cyclic.Orders.Joint.Radix
end
