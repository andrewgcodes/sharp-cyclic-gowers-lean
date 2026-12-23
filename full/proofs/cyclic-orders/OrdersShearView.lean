import OrdersShearPoint

/-! Read the ordered model as a translation together
with all coefficients. The change of coordinates respects
products, axes and right lattice equivalence. -/
noncomputable section
namespace Cyclic.Orders.Joint.Shear
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {k r i j n A : ℕ}
open ArrayLift (Layer profile)
open Nil (Vec)
open Nil (axis)
variable {v w : Vec (dim k r)} {P : Coefficients k r} {x y : Shifts k r}


def view (k r : ℕ) (v : Vec (dim k r)) : State k r :=
  (pack k r).symm ((raw k r).encode v)

lemma view_point (P : Coefficients k r) (u : Shifts k r) :
    view k r (point P u) = lift P u := by
  rw [view,point,Nil.Raw.encode_decode,Equiv.symm_apply_apply]

lemma view_mul (v w : Vec (dim k r)) :
    view k r ((raw k r).model.mul v w) = view k r v * view k r w := by
  unfold view
  rw [Nil.Raw.encode_mul]
  exact unpack_join _ _

lemma view_axis (i : Fin (dim k r)) (s : ℝ) :
    view k r (axis i s) = atom (order k r i) s := by
  rw [view,Nil.Raw.encode_axis,unpack_axis]

theorem view_equiv (h : (raw k r).model.EquivMod v w) :
    ∃ z ∈ lattice k r, view k r v * z = view k r w := by
  obtain ⟨u,hu,he⟩ := ((raw k r).encode_equiv_iff v w).mp h
  refine ⟨(pack k r).symm u,(unpack_integral u).mpr hu,?_⟩
  unfold view
  rw [← unpack_join]
  exact congrArg (pack k r).symm he

theorem equiv_grid (h : (raw k r).model.EquivMod v w) :
    IsGrid ((view k r w).base - (view k r v).base) := by
  obtain ⟨z,hz,he⟩ := view_equiv h
  rw [← he,base_mul,add_sub_cancel_left]
  exact hz.1

theorem equiv_coeff (h : (raw k r).model.EquivMod v w)
    (hb : (view k r v).base = (view k r w).base) :
    IsIntegral ((view k r w).poly - (view k r v).poly) := by
  obtain ⟨z,hz,he⟩ := view_equiv h
  have hu : z.base = 0 := by
    rw [← he,base_mul] at hb
    exact add_left_cancel (hb.symm.trans (add_zero _).symm)
  rw [← he,poly_mul,hu,shift_zero,add_sub_cancel_right]
  exact hz.2

#print axioms view_point
#print axioms view_mul
#print axioms view_axis
#print axioms view_equiv
#print axioms equiv_grid
#print axioms equiv_coeff

end Cyclic.Orders.Joint.Shear
end
