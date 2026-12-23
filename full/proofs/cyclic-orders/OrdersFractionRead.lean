import OrdersFractionScalar

/-! Integer detection suffices to factor the full
real map. The integral coordinate map of a frame has a
kernel spanned by its integer points. -/
noncomputable section
namespace Cyclic.Orders.Joint.Fraction
open Finset Module
open NearFour (Vec Lifts Freiman Separate BiAffine)
open NearFour.Exact
open NearFour.Exact.Periods (dot Frame)
open NearFour.Exact.KernelGrid (cast cast_integral cast_surj)
open Sharp (eps)
open Coord (integral)
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false
variable {d r s p l n m B A t : ℕ} {U : Vec d}


theorem through {A : Vec d →ₗ[ℝ] Vec l} {L : Vec d →ₗ[ℝ] Vec r}
    (h : A.ker ≤ L.ker) :
    ∃ R : Vec l →ₗ[ℝ] Vec r, ∀ x, R (A x) = L x := by
  obtain ⟨S,hS⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  refine ⟨(L.comp S).comp A.range.subtype.leftInverse,fun x => ?_⟩
  change L (S (A.range.subtype.leftInverse (A.range.subtype (A.rangeRestrict x)))) = L x
  rw [LinearMap.leftInverse_apply_of_inj A.range.ker_subtype]
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply LinearMap.mem_ker.mp
  apply h
  rw [LinearMap.mem_ker,map_sub,sub_eq_zero]
  exact congrArg (fun y : A.range => y.val) (LinearMap.ext_iff.mp hS (A.rangeRestrict x))

lemma frame_integer (F : Frame n B U l) (x : Vec d) (hx : integral x) :
    integral (F.axis x) := by
  obtain ⟨z,rfl⟩ := cast_surj hx
  exact F.integral z

theorem frame_readout (F : Frame n B U l) (L : Vec d →ₗ[ℝ] Vec r)
    (he : ∀ x, integral x → (dot U x = 0 ↔ L x = 0)) :
    ∃ R : Vec l →ₗ[ℝ] Vec r, ∀ x, R (F.axis x) = L x := by
  apply through
  rw [← KernelGrid.span_eq F.axis (frame_integer F)]
  apply Submodule.span_le.mpr
  intro x hx
  obtain ⟨hi,hz⟩ := (KernelGrid.mem F.axis x).mp hx
  apply LinearMap.mem_ker.mpr
  exact (he x hi).mp (by rw [F.recover,hz,map_zero])

#print axioms through
#print axioms frame_integer
#print axioms frame_readout

end Cyclic.Orders.Joint.Fraction
end
