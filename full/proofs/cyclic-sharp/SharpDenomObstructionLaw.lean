import SharpObstructionDefs

/-! The three visible layers of the shift model and the effect of
commutation. The first commutator has only an affine and constant
part. A second commutator reads that affine part by evaluation. -/

noncomputable section
namespace Cyclic.Sharp.Obstruction
open Coord Sparse
open Coord.Resolution (Mat dot quad ev)
open scoped Classical BigOperators
set_option autoImplicit false
variable {r : ℕ}

namespace Layers

def A (x : Vec (dim r)) : Mat r := (read r x).A
def b (x : Vec (dim r)) : Vec r := (read r x).B ()
def c (x : Vec (dim r)) : ℝ := (read r x).p.v ()

def make (a : Vec r) (P : Mat r) (v : Vec r) (w : ℝ) : Vec (dim r) :=
  Shift.pack () (⟨a,⟨0,0,0,fun _ => w⟩,fun _ => v,P⟩ : Elt r)

@[simp] theorem time_make (a : Vec r) (P : Mat r) (v : Vec r) (w : ℝ) :
    time r (make a P v w) = a := by simp [time,read,make]
@[simp] theorem A_make (a : Vec r) (P : Mat r) (v : Vec r) (w : ℝ) :
    A (make a P v w) = P := by simp [A,read,make]
@[simp] theorem b_make (a : Vec r) (P : Mat r) (v : Vec r) (w : ℝ) :
    b (make a P v w) = v := by simp [b,read,make]
@[simp] theorem c_make (a : Vec r) (P : Mat r) (v : Vec r) (w : ℝ) :
    c (make a P v w) = w := by simp [c,read,make]

theorem ext {x y : Vec (dim r)} (ha : time r x = time r y) (hA : A x = A y)
    (hb : b x = b y) (hc : c x = c y) : x = y := by
  apply Shift.read_inj (τ := ())
  apply Shift.ext_get
  intro j
  cases j with
  | time i => exact congrFun ha i
  | quad q => exact congrFun hA q
  | aff i j => exact congrFun hb j
  | v i => exact hc
  | x i => exact i.elim
  | s i j | tc i j => exact Fin.elim0 j

theorem center_eq (u : ℝ) : center r u = make (0 : Vec r) 0 0 u := rfl

theorem as_center {x : Vec (dim r)} (ha : time r x = 0) (hA : A x = 0)
    (hb : b x = 0) : x = center r (c x) := by
  rw [center_eq]
  apply ext <;> simp only [time_make,A_make,b_make,c_make,ha,hA,hb]

theorem center_zero : center r 0 = 0 := by
  rw [center_eq]
  apply ext <;> simp only [time_make,A_make,b_make,c_make] <;> rfl

theorem agree {x y : Vec (dim r)} (h : (model r).Agree 2 x y) :
    time r x = time r y ∧ A x = A y := by
  constructor
  · funext i
    exact h (Shift.key () (.time i : Slot r)) (by rw [model,Shift.model_weight]; exact Nat.lt_succ_self 1)
  · funext q
    exact h (Shift.key () (.quad q : Slot r)) (by rw [model,Shift.model_weight]; exact Nat.lt_succ_self 1)

variable (x y : Vec (dim r))

theorem time_mul : time r ((model r).mul x y) = time r x + time r y := by
  simp only [time,read,model,Shift.read_mul,Shift.op_a]

theorem A_mul : A ((model r).mul x y) = A x + A y := by
  simp only [A,read,model,Shift.read_mul,Shift.op]

theorem b_mul : b ((model r).mul x y) = b x + b y + Resolution.lin (A x) (time r y) := by
  simp only [b,read,model,Shift.read_mul,Shift.op,Shift.matrix_top,A,time]

theorem c_mul : c ((model r).mul x y) = c x + dot (b x) (time r y) +
    quad (A x) (time r y) + c y := by
  simp [c,b,A,time,read,model,Shift.op,target,Shift.eval,ev,lengths]

theorem comm_reorder :
    (model r).mul ((model r).comm x y) ((model r).mul y x) = (model r).mul x y := by
  rw [Model.comm,Model.inv_mul_cancel_right]

theorem time_comm : time r ((model r).comm x y) = 0 := by
  have h := congrArg (time r) (comm_reorder x y)
  rw [time_mul,time_mul,time_mul,add_comm (time r y)] at h
  exact add_right_cancel (h.trans (zero_add _).symm)

theorem A_comm : A ((model r).comm x y) = 0 := by
  have h := congrArg A (comm_reorder x y)
  rw [A_mul,A_mul,A_mul,add_comm (A y)] at h
  exact add_right_cancel (h.trans (zero_add _).symm)

theorem b_comm : b ((model r).comm x y) =
    Resolution.lin (A x) (time r y) - Resolution.lin (A y) (time r x) := by
  have h := congrArg b (comm_reorder x y)
  rw [b_mul,A_comm,Resolution.zero_lin,add_zero,b_mul,b_mul] at h
  rw [eq_sub_of_add_eq h]
  abel

theorem central_comm (ha : time r x = 0) (hA : A x = 0) :
    (model r).comm x y = center r (dot (b x) (time r y)) := by
  have hb : b ((model r).comm x y) = 0 := by
    rw [b_comm,ha,hA,Resolution.lin_zero,Resolution.zero_lin,sub_zero]
  have h := congrArg c (comm_reorder x y)
  simp only [c_mul,hb,A_comm,ha,hA,Resolution.dot_zero,Resolution.zero_dot,
    Resolution.quad_zero,Resolution.zero_quad] at h
  rw [as_center (time_comm x y) (A_comm x y) hb]
  congr 1
  linarith only [h]

theorem mul_center (w : ℝ) :
    (model r).mul x (center r w) = make (time r x) (A x) (b x) (c x + w) := by
  rw [center_eq]
  apply ext <;> simp [time_mul,A_mul,b_mul,c_mul]

#print axioms b_comm
#print axioms central_comm
end Layers
end Cyclic.Sharp.Obstruction
end
