import OrdersRadixPeriodicSlope

/-! Compare both metrics at the original positions. The generator
and the Lipschitz bound are uniform in the sample, even when the
displacement is represented by a large integer lift. -/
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


def PeriodicBlock.atTime [NeZero N] (R : PeriodicBlock F A t i l)
    (v : ZMod N →+ Point (ZMod p)) (x : ZMod N) :=
  R.model.orbit (R.generator v) x

theorem PeriodicBlock.distance [NeZero N] (R : PeriodicBlock F A t i l)
    (v : ZMod N →+ Point (ZMod p)) (hu : Nil.integral u) (hb : ∀ a, |u a| ≤ (2:ℝ)^n)
    (hs : Nil.integral (t u-tripleCenter s)) (x y : ZMod N) :
    (F.model i l).wordDist (F.point i l (tripleCenter (s + v x)))
      (F.point i l (tripleCenter (s + v y))) ≤
      (2:ℝ)^(chainRate 3 (C+A)*n) * R.model.wordDist (R.atTime v x) (R.atTime v y) ∧
    (F.model i l).dist (F.point i l (tripleCenter (s + v x)))
      (F.point i l (tripleCenter (s + v y))) ≤
      (2:ℝ)^(chainRate 3 (C+A)*n) * R.model.dist (R.atTime v x) (R.atTime v y) := by
  have hx := R.site v hu hb hs x
  have hy := R.site v hu hb hs y
  rw [ArrayLift.word_congr hx hy,(F.model i l).dist_congr hx hy]
  exact (R.observes u hu hb).2 (R.atTime v x) (R.atTime v y)

abbrev PeriodicFamily (F : PairFamily p U C n axis) (A : ℕ) (t : Sample m → Vec 3) :=
  ∀ i l, PeriodicBlock F A t i l

theorem PairFamily.periodic (F : PairFamily p U C n axis) (hn : 1 ≤ n) (hm : m ≤ A*n)
    (ht : ∀ h, Depth 0 1 (fun u => t u h)) : Nonempty (PeriodicFamily F A t) :=
  ⟨fun i l => Classical.choice (F.periodicBlock hn hm ht i l)⟩

#print axioms PeriodicBlock.distance
#print axioms PairFamily.periodic

end Cyclic.Orders.Joint.Radix
end
