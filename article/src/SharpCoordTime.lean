import SharpObstructionDefs
import SharpCoordCycle

/-! Horizontal coordinates of every cycle are scalar multiples of
their first sample. The time slots of the obstruction model all have
weight one, so their velocities lie in the period grid. -/
noncomputable section
namespace Cyclic.Sharp.Obstruction
open Coord Balance Vertical Sparse
open scoped Classical
set_option autoImplicit false
variable {d p r : ℕ} {G : Model d}

theorem path_one (u : Cycle G p) (i : Fin d) (hi : G.w i = 1) (n : ℤ) :
    u.path n i = (n:ℝ) * u.path 1 i := by
  have he : part G 1 (u.path n) = (n:ℝ) • part G 1 (u.path 1) := by
    rw [u.first,u.first,Int.cast_one,one_smul]
  have h := congrFun he ((place G 1).symm ⟨i,hi⟩)
  simpa only [Pi.smul_apply,smul_eq_mul,part_apply,Equiv.apply_symm_apply] using h

theorem horizontal_pairing (u : Cycle G p) (l : Z d) (hl : Horizontal G l) (n : ℤ) :
    pairing l (u.path n) = (n:ℝ) * pairing l (u.path 1) := by
  simp only [pairing,LinearMap.coe_mk,AddHom.coe_mk,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : G.w i = 1
  · rw [path_one u i hi]; ring
  simp [hl.2 i hi]

def timeIndex (i : Fin r) : Fin (dim r) := Shift.key () (Shift.Slot.time i : Slot r)
def time_label (i : Fin r) : Z (dim r) := Pi.single (timeIndex i) 1

lemma time_apply (i : Fin r) (x : Vec (dim r)) : time r x i = x (timeIndex i) := rfl

lemma time_weight (i : Fin r) : (model r).w (timeIndex i) = 1 :=
  Shift.model_weight () (Shift.Slot.time i : Slot r)

theorem time_label_horizontal (i : Fin r) : Horizontal (model r) (time_label i) := by
  constructor
  · intro h
    have he := congrFun h (timeIndex i)
    simp [time_label] at he
  intro j hj
  exact Pi.single_eq_of_ne (show j ≠ timeIndex i from fun h => hj (h.symm ▸ time_weight i)) _

theorem time_pairing (i : Fin r) (x : Vec (dim r)) :
    pairing (time_label i) x = time r x i := by
  simp [time_label,pairing,Pi.single_apply,time_apply]

theorem time_path (u : Cycle (model r) p) (n : ℤ) :
    time r (u.path n) = (n:ℝ) • time r (u.path 1) :=
  funext fun i => path_one u _ (time_weight i) n

theorem time_integral (u : Cycle (model r) p) : integral ((p:ℝ) • time r (u.path 1)) := by
  have hi : integral (time r (u.path p)) := fun i => u.integral_period (timeIndex i)
  rwa [time_path,Int.cast_natCast] at hi

theorem time_rep [NeZero p] (u : Cycle (model r) p) (x : ZMod p) :
    time r (u.rep x) = (x.val:ℝ) • time r (u.path 1) := by
  rw [Cycle.rep,time_path,Int.cast_natCast]

#print axioms horizontal_pairing
#print axioms time_label_horizontal
#print axioms time_pairing
#print axioms time_path
#print axioms time_integral
#print axioms time_rep
end Cyclic.Sharp.Obstruction
