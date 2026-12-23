import OrdersShearAdd

/-! Both phases use the same additive map into the
ordered product. Its lattice return condition records
the integral lifts in both original tuples. -/
noncomputable section
namespace Cyclic.Orders.Joint.Shear
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {k r i j n A : ℕ}
open ArrayLift (Layer profile)
open Nil (Vec)
open Gowers
variable {s : ℕ} {B : ℝ} {a b : ℂ} {X Y : Vec r} {U V : Vec s}
variable {P : Coefficients k r} {x y : Shifts k r}


variable (F : CubicForm r) (H : QuadraticForm s)

lemma combine_mul (x y : Vec (dim 3 r)) (u v : Vec (dim 2 s)) :
    (combined r s).mul (combine x u) (combine y v) =
      combine ((raw 3 r).model.mul x y) ((raw 2 s).model.mul u v) := by
  apply Nil.Interleaved.ext_read (factors r s)
  intro j
  unfold combined combine
  rw [Nil.Interleaved.read_mul,Nil.Interleaved.read_pack,Nil.Interleaved.read_pack,Nil.Interleaved.read_pack]
  cases j <;> rfl

theorem joint_add (X Y : Vec r) (U V : Vec s) :
    jointPoint F H (X+Y) (U+V) =
      (combined r s).mul (jointPoint F H X U) (jointPoint F H Y V) := by
  unfold jointPoint
  rw [combine_mul,← point_add,← point_add]
  rfl

theorem joint_integral :
    Nil.integral (jointPoint F H X U) ↔ Nil.integral X ∧ Nil.integral U := by
  unfold jointPoint combine
  rw [Nil.Interleaved.integral_iff (factors r s)]
  simp only [Nil.Interleaved.read_pack]
  constructor
  · intro h
    exact ⟨(repeated_grid (by decide : 1 ≤ 3)).mp
        ((point_integral (nearest_integral (trilinear F))).mp (h false)),
      (repeated_grid (by decide : 1 ≤ 2)).mp
        ((point_integral (nearest_integral (bilinear H))).mp (h true))⟩
  rintro ⟨hx,hu⟩ j
  cases j
  · exact (point_integral (nearest_integral (trilinear F))).mpr
      ((repeated_grid (by decide : 1 ≤ 3)).mpr hx)
  exact (point_integral (nearest_integral (bilinear H))).mpr
    ((repeated_grid (by decide : 1 ≤ 2)).mpr hu)

theorem joint_congr (hx : Nil.integral (Y-X)) (hu : Nil.integral (V-U)) :
    (combined r s).EquivMod (jointPoint F H X U) (jointPoint F H Y V) := by
  refine Nil.Model.equiv_iff.mpr
    ⟨jointPoint F H (Y-X) (V-U),(joint_integral F H).mpr ⟨hx,hu⟩,?_⟩
  rw [← joint_add,show X+(Y-X) = Y by abel,show U+(V-U) = V by abel]

#print axioms combine_mul
#print axioms joint_add
#print axioms joint_integral
#print axioms joint_congr

end Cyclic.Orders.Joint.Shear
end
