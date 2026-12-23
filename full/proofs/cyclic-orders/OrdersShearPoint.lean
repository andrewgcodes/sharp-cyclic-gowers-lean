import OrdersShearGrading

/-! The same ordered point construction applies to free
integer curves and joint sample arrays. An integral tensor
sends changes of integer lift to exact lattice corrections. -/
noncomputable section
namespace Cyclic.Orders.Joint.Shear
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {k r i j n A : ℕ}
open ArrayLift (Layer profile)
open Nil (Vec)
open Nil (Grading curveGrading)
variable {X : Type} (D : Grading X) {t : X → Shifts k r}


def point (P : Coefficients k r) (u : Shifts k r) :=
  (raw k r).decode (pack k r (lift P u))

theorem point_grade (ht : ∀ j i, D.deg 1 (fun x => t x j i))
    (P : Coefficients k r) (a : Fin (dim k r)) :
    D.deg (grade k r a) (fun x => point P (t x) a) :=
  (raw k r).decode_deg D (p:=fun x => pack k r (lift P (t x)))
    (packed_grade D ht P) a

theorem point_curve {v : ℤ → Shifts k r}
    (hv : ∀ j i, curveGrading.deg 1 (fun x => v x j i)) (P : Coefficients k r) :
    (raw k r).model.Curve (fun x => point P (v x)) :=
  point_grade curveGrading hv P

theorem point_joint {m : ℕ} {v : ℤ × ArrayLift.Sample m → Shifts k r}
    (hv : ∀ j i, ArrayLift.JointPoly 1 (fun x => v x j i)) (P : Coefficients k r) :
    ArrayLift.JointFamily (raw k r).model.w (fun x => point P (v x)) :=
  point_grade (ArrayLift.jointGrading m) (t:=v) hv P

theorem point_congr {P : Coefficients k r} (hp : IsIntegral P)
    {u v : Shifts k r} (hu : IsGrid (v-u)) :
    (raw k r).model.EquivMod (point P u) (point P v) := by
  obtain ⟨z,hz,he⟩ := lift_congr hp hu
  unfold point
  rw [Nil.Raw.decode_equiv_iff]
  refine ⟨pack k r z,(pack_integral z).mpr hz,?_⟩
  change join k r (pack k r (lift P u)) (pack k r z) = _
  rw [join,Equiv.symm_apply_apply,Equiv.symm_apply_apply,he]

#print axioms point_grade
#print axioms point_curve
#print axioms point_joint
#print axioms point_congr

end Cyclic.Orders.Joint.Shear
end
