import OrdersRadixCurveRows

/-! Use the image of one under the physical homomorphism.
Taking each new factor on the left respects the right lattice
relation at the previous stage. The resulting period is exact
up to the kernel of the projected homomorphism. -/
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


def PairFamily.slope (F : PairFamily p U C n axis) (v : ZMod N →+ Point (ZMod p))
    (i : Fin r) (l : Fin (U*n)) := F.point i l (tripleCenter (v 1))

theorem PairFamily.powers (F : PairFamily p U C n axis) (v : ZMod N →+ Point (ZMod p))
    (i : Fin r) (l : Fin (U*n)) (q : ℕ) :
    (F.model i l).EquivMod (F.point i l (tripleCenter (v q)))
      ((F.model i l).pow (F.slope v i l) q) := by
  induction q with
  | zero =>
    rw [Nat.cast_zero,map_zero,F.zero,Model.pow_zero]
  | succ q ih =>
    have ha := F.add i l (v 1) (v q) (tripleCenter (v 1)) (by simp)
    rw [Nat.cast_succ,map_add,add_comm (v (q:ZMod N))]
    rw [add_comm q 1,Model.pow_add,Model.pow_one]
    exact ha.trans (ih.mul_left (F.slope v i l))

theorem PairFamily.returns (F : PairFamily p U C n axis) (v : ZMod N →+ Point (ZMod p))
    (i : Fin r) (l : Fin (U*n)) (q : ℕ) :
    Nil.integral ((F.model i l).pow (F.slope v i l) q) ↔
      pairProjection p (axis i) (v q) = 0 := by
  have he := F.powers v i l q
  have hk := F.kernel i l 0 (v q)
  rw [F.zero,map_zero] at hk
  have hz (x : Vec (F.dim i l)) : (F.model i l).EquivMod 0 x ↔ Nil.integral x := by
    rw [Model.EquivMod,Model.inv_zero,Model.zero_mul]
  rw [← hz]
  exact ⟨fun h => (hk.mp (h.trans he.symm)).symm,fun h => (hk.mpr h.symm).trans he⟩

#print axioms PairFamily.powers
#print axioms PairFamily.returns

end Cyclic.Orders.Joint.Radix
end
