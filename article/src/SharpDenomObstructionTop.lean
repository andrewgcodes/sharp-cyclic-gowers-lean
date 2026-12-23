import SharpDenomObstructionLaw

/-! A subgroup that fills the first layer fills the whole model.
The diagonal quadratic form turns each translation into the required
affine coefficient. Positive clock dimension then supplies constants. -/

noncomputable section
namespace Cyclic.Sharp.Obstruction
open Coord Sparse
open Coord.Resolution (Mat dot quad ev)
open scoped Classical BigOperators
set_option autoImplicit false
variable {r : ℕ}

namespace Layers

def diagonal (r : ℕ) : Mat r := fun q => if q.IsDiag then 1 else 0

@[simp] theorem diagonal_apply (y : Vec r) : Resolution.lin (diagonal r) y = y := by
  funext i
  simp [Resolution.lin,Resolution.row,diagonal,Sym2.mk_isDiag_iff,dot,ite_mul]

variable (H : Subgroup (model r).Point)

theorem comm_mem {x y : Vec (dim r)}
    (hx : (model r).ofVec x ∈ H) (hy : (model r).ofVec y ∈ H) :
    (model r).ofVec ((model r).comm x y) ∈ H := by
  rw [Model.comm]
  exact H.mul_mem (H.mul_mem hx hy) (H.inv_mem (H.mul_mem hy hx))

def Full := ∀ a : Vec r, ∀ P : Mat r, ∃ x : Vec (dim r),
  (model r).ofVec x ∈ H ∧ time r x = a ∧ A x = P

namespace Full
variable {H} (h : Full H)
include h

theorem affine (v : Vec r) : ∃ x : Vec (dim r), (model r).ofVec x ∈ H ∧
    time r x = 0 ∧ A x = 0 ∧ b x = v := by
  obtain ⟨x,hx,_,hxA⟩ := h 0 (diagonal r)
  obtain ⟨y,hy,hya,hyA⟩ := h v 0
  refine ⟨_,comm_mem H hx hy,time_comm _ _,A_comm _ _,?_⟩
  rw [b_comm,hxA,hya,hyA,diagonal_apply,Resolution.zero_lin,sub_zero]

theorem constant (hr : 0 < r) (t : ℝ) : (model r).ofVec (center r t) ∈ H := by
  let i : Fin r := ⟨0,hr⟩
  obtain ⟨x,hx,hxa,hxA,hxb⟩ := h.affine (axis i t)
  obtain ⟨y,hy,hya,_⟩ := h (axis i 1) 0
  have he := comm_mem H hx hy
  rwa [central_comm x y hxa hxA,hxb,hya,Resolution.axis_dot,axis_self,one_mul] at he

theorem reach (hr : 0 < r) (z : Vec (dim r)) : (model r).ofVec z ∈ H := by
  obtain ⟨x,hx,hxa,hxA⟩ := h (time r z) (A z)
  obtain ⟨y,hy,hya,hyA,hyb⟩ := h.affine (b z - b x)
  let u := (model r).mul x y
  have hu : (model r).ofVec u ∈ H := H.mul_mem hx hy
  have ua : time r u = time r z := by unfold u; rw [time_mul,hxa,hya,add_zero]
  have uA : A u = A z := by unfold u; rw [A_mul,hxA,hyA,add_zero]
  have ub : b u = b z := by
    unfold u
    rw [b_mul,hya,Resolution.lin_zero,hyb,add_zero,add_sub_cancel]
  have he : (model r).mul u (center r (c z-c u)) = z := by
    rw [mul_center,ua,uA,ub,add_sub_cancel]
    apply ext <;> simp
  rw [← he]
  exact H.mul_mem hu (h.constant hr _)

end Full
end Layers

theorem horizontal_top (hr : 0 < r) (H : Subgroup (model r).Point)
    (h : ∀ x : Vec (dim r), ∃ y : Vec (dim r), (model r).ofVec y ∈ H ∧ (model r).Agree 2 y x) :
    H = ⊤ := by
  have hh : Layers.Full H := by
    intro a P
    obtain ⟨y,hy,he⟩ := h (Layers.make a P 0 0)
    refine ⟨y,hy,?_⟩
    simpa only [Layers.time_make,Layers.A_make] using Layers.agree he
  exact H.eq_top_iff'.mpr fun x => hh.reach hr ((model r).ofVec.symm x)

open Vertical

theorem horizontal_top_part (hr : 0 < r) (H : Subgroup (model r).Point)
    (h : ∀ a : Horiz (model r), ∃ y : Vec (dim r), (model r).ofVec y ∈ H ∧
       part (model r) 1 y = a) : H = ⊤ := by
  apply horizontal_top hr H
  intro x
  obtain ⟨y,hy,hp⟩ := h (part (model r) 1 x)
  refine ⟨y,hy,fun i hi => ?_⟩
  have hw : (model r).w i = 1 := by have := (model r).positive i; omega
  have he := congrArg (fun v => lift (model r) 1 v i) hp
  simpa only [lift_part,hw,if_true] using he

#print axioms horizontal_top
#print axioms horizontal_top_part
end Cyclic.Sharp.Obstruction
end
