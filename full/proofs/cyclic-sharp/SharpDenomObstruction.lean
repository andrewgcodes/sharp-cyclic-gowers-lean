import SharpDenomObstructionTop
import SharpCoordExp

/-! Every nontrivial normal subgroup meets the constant coordinate.
Closure under real powers of those constants fills the entire line. -/

noncomputable section
namespace Cyclic.Sharp.Obstruction
open Coord Sparse
open Coord.Resolution (Mat dot quad ev)
open scoped Classical BigOperators
set_option autoImplicit false
variable {r : ℕ}

namespace Layers

theorem center_level (w : ℝ) : (model r).level 3 (center r w) := by
  rw [model,center,Shift.level_iff]
  refine ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,?_,fun _ _ => rfl⟩
  intro i hi
  simp [Shift.centerWt] at hi

theorem center_log (w : ℝ) : (model r).log (center r w) = center r w := by
  have h : (model r).Agree 3 (center r w) 0 := center_level w
  funext i
  simpa using (model r).log_diff h i ((model r).degree i)

theorem center_scale (w t : ℝ) : t • center r w = center r (t*w) := by
  rw [center_eq,center_eq]
  apply ext
  · change t • time r (make (0:Vec r) 0 0 w) = _
    rw [time_make,time_make,smul_zero]
  · change t • A (make (0:Vec r) 0 0 w) = _
    rw [A_make,A_make,smul_zero]
  · change t • b (make (0:Vec r) 0 0 w) = _
    rw [b_make,b_make,smul_zero]
  · change t * c (make (0:Vec r) 0 0 w) = _
    rw [c_make,c_make]

theorem center_power (w t : ℝ) :
    (model r).exp (t • (model r).log (center r w)) = center r (t*w) := by
  rw [center_log,center_scale]
  exact (model r).log_injective (by rw [Model.log_exp,center_log])

variable (H : Subgroup (model r).Point) [hH : H.Normal]

theorem comm_normal {x : Vec (dim r)} (hx : (model r).ofVec x ∈ H) (y : Vec (dim r)) :
    (model r).ofVec ((model r).comm x y) ∈ H := by
  rw [Model.comm_eq,commutatorElement_def]
  have h := H.mul_mem hx (hH.conj_mem _ (H.inv_mem hx) ((model r).ofVec y))
  simpa only [mul_assoc] using h

theorem normal_meets (hne : H ≠ ⊥) :
    ∃ w : ℝ, w ≠ 0 ∧ (model r).ofVec (center r w) ∈ H := by
  by_contra! hc
  have hz (w : ℝ) (hw : (model r).ofVec (center r w) ∈ H) : w = 0 :=
    by_contra fun h => hc w h hw
  have lower (x : Vec (dim r)) (hx : (model r).ofVec x ∈ H)
      (ha : time r x = 0) (hA : A x = 0) : x = 0 := by
    have hb : b x = 0 := by
      funext i
      have he := comm_normal H hx (make (axis i 1) 0 0 0)
      rw [central_comm _ _ ha hA,time_make,Resolution.dot_axis,mul_one] at he
      exact hz _ he
    have he := as_center ha hA hb
    have hc' := hz (c x) (he ▸ hx)
    rw [he,hc',center_zero]
  apply hne
  apply le_bot_iff.mp
  intro g hg
  let x := (model r).ofVec.symm g
  have hx : (model r).ofVec x ∈ H := hg
  have he (y : Vec (dim r)) :
      Resolution.lin (A x) (time r y) - Resolution.lin (A y) (time r x) = 0 := by
    rw [← b_comm,lower _ (comm_normal H hx y) (time_comm _ _) (A_comm _ _)]
    rfl
  have ha : time r x = 0 := by
    simpa using he (make (0 : Vec r) (diagonal r) 0 0)
  have hA : A x = 0 := by
    funext q
    induction q using Sym2.ind with
    | _ i j =>
      have e := congrFun (he (make (axis j 1) 0 0 0)) i
      simpa using e
  change (model r).ofVec x = 1
  rw [lower x hx ha hA]
  rfl

end Layers

theorem normal_center (H : Subgroup (model r).Point) [H.Normal] (hne : H ≠ ⊥)
    (hpow : ∀ x : Vec (dim r), (model r).ofVec x ∈ H →
      ∀ t : ℝ, (model r).ofVec ((model r).exp (t • (model r).log x)) ∈ H)
    (c : ℝ) : (model r).ofVec (center r c) ∈ H := by
  obtain ⟨w,hw,hm⟩ := Layers.normal_meets H hne
  have he := hpow _ hm (c / w)
  rwa [Layers.center_power,div_mul_cancel₀ _ hw] at he

#print axioms Layers.normal_meets
#print axioms normal_center
#print axioms horizontal_top_part
end Cyclic.Sharp.Obstruction
end
