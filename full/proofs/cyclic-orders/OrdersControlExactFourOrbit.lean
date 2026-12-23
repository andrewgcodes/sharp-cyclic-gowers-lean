import OrdersControlExactFourMatrix
import OrdersControlMultiForm
import OrdersUnitsNearFourAffine

/-! Lifted characters give cubes by functoriality from an additive group
of step one. No estimate on the entries of the homomorphism is needed. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open scoped Classical BigOperators
set_option autoImplicit false

namespace Primitive
open Gate.Compiler (Z)
open Row
open scoped Matrix
variable {r : ℕ} {Y : Type}

namespace Action
variable {S : Shape r Y} {f : Op r Y} (h : Action S f)

variable [Fintype Y] [DecidableEq Y]

open Agreement.Multi (flat)

def point (u : Vec r) := S.pat.coords 1 (fun _ => h.mat u)

lemma matrix (u : Vec r) : S.pat.matrix 1 (h.point u) = fun _ => h.mat u :=
  S.pat.matrix_coords 1 (h.valid u)

lemma point_add (u v : Vec r) :
    h.point (u+v) = (S.pat.model 1).mul (h.point u) (h.point v) := by
  apply S.pat.matrix_inj 1
  rw [matrix,Pattern.matrix_mul,matrix,matrix,h.mat_add]
  rfl

lemma point_int {u : Vec r} (hu : Nil.integral u) : Nil.integral (h.point u) :=
  S.pat.coords_integral 1 (M := fun _ => h.mat u) fun _ i j => h.mat_int hu i j

def hom : (flat r 0).Hom (S.pat.model 1) where
  toFun := h.point
  mul := h.point_add
  level n u hu := by
    by_cases hn : n ≤ 1
    · exact (S.pat.model 1).level_mono hn ((S.pat.model 1).level_one _)
    have he : h.point 0 = 0 := by
      have hh := h.point_add 0 0
      rw [zero_add] at hh
      exact (show h.point 0 = (S.pat.model 1).mul ((S.pat.model 1).inv (h.point 0))
        ((S.pat.model 1).mul (h.point 0) (h.point 0)) by rw [Nil.Model.inv_mul_cancel]).trans
        (by rw [← hh,Nil.Model.inv_mul])
    rw [show u = 0 from funext (fun i => hu i (lt_of_not_ge hn)),he]
    exact (S.pat.model 1).level_zero _
  lattice _ hu := h.point_int hu

theorem poly {H : Type} [AddCommGroup H] {u : H → Vec r} (hu : AffineLift u) :
    (S.pat.model 1).Polynomial (fun x => h.point (u x)) := by
  apply h.hom.polynomial (p := u)
  intro k y v
  obtain ⟨g,hg,he⟩ := hu.cube k y v
  refine ⟨g,((flat r 0).cube_iff _).mpr hg,fun w => Nil.Model.equiv_iff.mpr ?_⟩
  exact ⟨_,he w,add_sub_cancel ..⟩

#print axioms poly
end Action
end Primitive
end Cyclic.Orders.NearFour.Exact
end
