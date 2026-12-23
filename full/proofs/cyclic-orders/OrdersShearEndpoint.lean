import OrdersShearChain

/-! The base displacement along a short path is a valid
lift of the input difference. On the branch where the
specified difference is that lift, the phase has a small
representative modulo one. -/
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
variable {B : ℝ}
variable {L M : ℝ} {u : Vec (dim k r)}


theorem endpoint (hB : 1 ≤ B) (hx : ‖x‖ ≤ B)
    (h : (raw k r).model.Chain Nil.Model.isAxis (point P x) w L)
    (he : (raw k r).model.EquivMod w (point P y)) (hl : L ≤ 1) :
    ∃ z : Shifts k r, ‖z‖ ≤ L ∧ IsGrid (y-x-z) ∧
      (y-x = z → ∃ m : ℤ, |evaluate P y - evaluate P x - m| ≤ (B+1)^k*L) := by
  have hs := short_chain hB (by rw [point_base]; exact hx) h hl
  have hd := hs.1
  rw [point_base] at hd
  refine ⟨(view k r w).base-x,hd,?_,?_⟩
  · have hi := equiv_grid he
    rw [point_base] at hi
    rwa [show y-x-((view k r w).base-x) = y-(view k r w).base by abel]
  intro hz
  have hb : (view k r w).base = y := (sub_left_inj.mp hz).symm
  obtain ⟨m,hm⟩ := equiv_point he hb x
  exact ⟨m,by rw [← hm,sub_sub_cancel]; exact hs.2⟩

theorem short_word (hB : 1 ≤ B) (hx : ‖x‖ ≤ B)
    (h : L ∈ (raw k r).model.costs Nil.Model.isAxis (point P x) (point P y)) (hl : L ≤ 1) :
    ∃ z : Shifts k r, ‖z‖ ≤ L ∧ IsGrid (y-x-z) ∧
      (y-x = z → ∃ m : ℤ, |evaluate P y - evaluate P x - m| ≤ (B+1)^k*L) := by
  obtain ⟨w,hw,he⟩ := h
  exact endpoint hB hx hw he hl

#print axioms endpoint
#print axioms short_word

end Cyclic.Orders.Joint.Shear
end
