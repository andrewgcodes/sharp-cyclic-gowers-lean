import SharpObstructionDefs
import SharpGowersTwistAction

noncomputable section
namespace Cyclic.Sharp.Obstruction
open Coord Balance Sparse Filter Topology
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false

variable {r p : ℕ}

open Vertical (realZ)

theorem phase_norm (r : ℕ) (x : Vec (dim r)) : ‖phase r x‖ = 1 := Twist.phase_norm _

theorem rounded_add (a : Vec r) (k : Z r) :
    rounded (a + realZ k) = rounded a + k := by
  funext i
  simp only [rounded,realZ,Pi.add_apply,add_right_comm (a i) (↑(k i)),Int.floor_add_intCast]

theorem centered_add (a : Vec r) (k : Z r) :
    centered (a + realZ k) = centered a := by
  funext i
  simp only [centered,rounded_add,realZ,Pi.sub_apply,Pi.add_apply,Int.cast_add]
  ring

namespace Clock

def arg (a : Vec r) := -realZ (rounded a)

lemma arg_integral (a : Vec r) : integral (arg a) :=
  fun i => ⟨-rounded a i,by simp [arg,realZ]⟩

lemma arg_add (a : Vec r) (k : Z r) : arg (a + realZ k) + realZ k = arg a := by
  funext i
  simp only [arg,rounded_add,realZ,Pi.neg_apply,Pi.add_apply,Int.cast_add]
  ring

lemma sum_time (x y : Vec (dim r)) :
    time r ((model r).mul x y) = time r x + time r y := by
  unfold time read model
  rw [Shift.read_mul,Shift.op_a]

lemma time_integral_of_integral {x : Vec (dim r)} (hx : integral x) : integral (time r x) :=
  fun _ => hx _

lemma integral_vec {x : Vec r} (h : integral x) : ∃ n : Z r, x = realZ n := by
  choose n hn using h
  exact ⟨n,funext hn⟩

def value (g : Elt r) (u : Vec r) := (Shift.eval () g u).v ()

lemma phase_eq (x : Vec (dim r)) :
    phase r x = Gowers.e (value (read r x) (arg (time r x))) := by
  rw [value,Shift.eval_v,Shift.matrix_top]
  rfl

lemma op_value (g h : Elt r) (u : Vec r) :
    value (Shift.op () g h) u = value g (u+h.a) + value h u := by
  unfold value
  rw [Shift.op_eval]
  simp [target,lengths]

lemma phase_op (g h : Elt r) (hh : Shift.Integral h) :
    Gowers.e (value (Shift.op () g h) (arg (g.a+h.a))) = Gowers.e (value g (arg g.a)) := by
  obtain ⟨n,hn⟩ := integral_vec hh.1
  have he : arg (g.a+h.a) + h.a = arg g.a := by rw [hn,arg_add]
  obtain ⟨z,hz⟩ := (Shift.eval_integral () h hh (arg_integral (g.a+h.a))).2.2.2 ()
  rw [op_value,he,show value h (arg (g.a+h.a)) = (z:ℝ) from hz,Gowers.e_int]

lemma time_center (c : ℝ) (x : Vec (dim r)) :
    time r ((model r).mul (center r c) x) = time r x := by
  rw [sum_time]
  simp [time,read,center,Shift.central]

end Clock

theorem phase_lattice (r : ℕ) (x : Vec (dim r)) {y : Vec (dim r)} (hy : integral y) :
    phase r ((model r).mul x y) = phase r x := by
  rw [Clock.phase_eq,Clock.phase_eq,Clock.sum_time]
  have hh : Shift.Integral (read r y) := (Shift.integral_pack () _).mp (by
    unfold read
    rwa [Shift.pack_read])
  have he : read r ((model r).mul x y) = Shift.op () (read r x) (read r y) :=
    Shift.read_mul () _ _
  rw [he]
  exact Clock.phase_op _ _ hh

theorem phase_equiv {x y : Vec (dim r)} (h : (model r).EquivMod x y) :
    phase r x = phase r y := by
  obtain ⟨k,hk,rfl⟩ := Model.equiv_iff.mp h
  exact (phase_lattice r x hk).symm

theorem phase_center (r : ℕ) (c : ℝ) (x : Vec (dim r)) :
    phase r ((model r).mul (center r c) x) = Gowers.e c * phase r x := by
  rw [Clock.phase_eq,Clock.phase_eq,Clock.time_center]
  have he : read r ((model r).mul (center r c) x) =
      Shift.op () (Shift.central 0 (fun _ => c)) (read r x) := by
    unfold read center model
    rw [Shift.read_mul,Shift.read_pack]
  rw [he,Clock.op_value,Twist.phase_add]
  congr 2
  simp [Clock.value,Shift.eval_v,Shift.central,Resolution.ev]

#print axioms phase_lattice
#print axioms phase_equiv
#print axioms phase_center

end Cyclic.Sharp.Obstruction
end
