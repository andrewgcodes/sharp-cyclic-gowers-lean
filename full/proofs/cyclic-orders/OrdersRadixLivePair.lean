import OrdersRadixSlope

/-! An additive map from a cyclic clock gives a periodic generator
in every factor. The same generator works with all numerical offsets
and their arbitrary integral corrections. -/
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


theorem PairFamily.linear (F : PairFamily p U C n axis) (v : ZMod N →+ Point (ZMod p))
    (i : Fin r) (l : Fin (U*n)) : (F.model i l).Linear N (F.slope v i l) := by
  rw [Model.Linear,F.returns,ZMod.natCast_self,map_zero,map_zero]

theorem PairFamily.orbit [NeZero N] (F : PairFamily p U C n axis)
    (v : ZMod N →+ Point (ZMod p)) (i : Fin r) (l : Fin (U*n)) (x : ZMod N) :
    (F.model i l).EquivMod (F.point i l (tripleCenter (v x)))
      ((F.model i l).orbit (F.slope v i l) x) := by
  simpa only [ZMod.natCast_zmod_val,Model.orbit] using F.powers v i l x.val

theorem PairFamily.translate [NeZero N] (F : PairFamily p U C n axis)
    (v : ZMod N →+ Point (ZMod p)) (i : Fin r) (l : Fin (U*n)) (x : ZMod N)
    {s : Point (ZMod p)} {u : Vec 3} (hu : Nil.integral (u-tripleCenter s)) :
    (F.model i l).EquivMod (F.point i l (tripleCenter (s+v x)))
      ((F.model i l).mul (F.point i l u) ((F.model i l).orbit (F.slope v i l) x)) :=
  (F.add i l s (v x) u hu).trans ((F.orbit v i l x).mul_left _)

theorem PairFamily.filtered (F : PairFamily p U C n axis)
    {t : Sample m → Vec 3} (ht : ∀ h, Depth 0 1 (fun z => t z h)) (i : Fin r) (l : Fin (U*n)) :
    Filtered (F.model i l).w 0 (fun z => F.point i l (t z)) :=
  F.grade (fullGrading m) i l t ht

#print axioms PairFamily.linear
#print axioms PairFamily.orbit
#print axioms PairFamily.translate
#print axioms PairFamily.filtered

end Cyclic.Orders.Joint.Radix
end
