import SharpCoordSparseGroup

/-! Commutators of constant maps, and of translations with polynomials. -/
noncomputable section
namespace Cyclic.Sharp.Sparse.Shift
open Coord Finset
open Coord.Resolution (Mat ev dot quad)
set_option autoImplicit false
variable {ι κ : Type} {t : ι → ℕ} {r : ℕ}

def central (B : ι → Vec r) (v : ι → ℝ) : Elt κ t r :=
  ⟨0,⟨0,0,0,v⟩,B,0⟩

def translation (a : Vec r) : Elt κ t r := ⟨a,⟨0,0,0,0⟩,0,0⟩

def heis (g h : Elt κ t r) (i : ι) := ∑ j, g.p.tcoord i j * h.p.s i j

variable [DecidableEq ι] (τ : ι)

@[simp] lemma matrix_central (B : ι → Vec r) (v : ι → ℝ) (i : ι) :
    matrix τ (central B v : Elt κ t r) i = 0 := by simp [matrix,central]
@[simp] lemma matrix_translation (a : Vec r) (i : ι) :
    matrix τ (translation a : Elt κ t r) i = 0 := by simp [matrix,translation]

lemma swap_vertical {g h : Elt κ t r} (hg : g.a = 0) (hh : h.a = 0) :
    op τ g h = op τ (central 0 (fun i => heis g h i - heis h g i)) (op τ h g) := by
  apply Elt.ext
  · simp [central,hg,hh]
  · apply Point.eq_of_fields
    · simp [op,target,eval,central,add_comm]
    · simp [op,target,eval,central,add_comm]
    · simp [op,target,eval,central,add_comm]
    funext i
    simp [op,target,eval,central,hg,hh,ev,heis]
    ring
  · simp [op,central,hg,hh,add_comm]
  · simp [op,central,add_comm]

lemma op_translation (a b : Vec r) :
    op τ (translation a : Elt κ t r) (translation b) = translation (a+b) := by
  apply Elt.ext
  · rfl
  · apply Point.eq_of_fields
    all_goals simp [op,eval,translation,target,ev,matrix]
    rfl
  · funext i
    simp [op,translation,matrix]
  · simp [op,translation]

lemma swap_time (a : Vec r) {h : Elt κ t r} (hh : h.a = 0) :
    op τ (translation a) h = op τ
      (central (fun i => -Resolution.lin (matrix τ h i) a)
        (fun i => ev (matrix τ h i) (h.B i) 0 (-a)))
      (op τ h (translation a)) := by
  apply Elt.ext
  · simp [translation,central,hh]
  · apply Point.eq_of_fields
    · simp [op,eval,translation,central,target]
    · simp [op,eval,translation,central,target]
    · simp [op,eval,translation,central,target]
    funext i
    simp [op,eval,translation,central,target,matrix,ev,hh]
    simp only [quad,Resolution.lin_neg,Resolution.neg_dot,Resolution.dot_neg]
    ring
  · funext i
    simp [op,translation,central,matrix,hh]
  · simp [op,translation,central]

variable [Fintype ι] [Fintype κ]

def comm (g h : Elt κ t r) :=
  read τ ((model κ t r τ).comm (pack τ g) (pack τ h))

lemma comm_of_op {g h l : Elt κ t r} (he : op τ g h = op τ l (op τ h g)) :
    comm τ g h = l := by
  have eq : (model κ t r τ).mul (pack τ g) (pack τ h) =
      (model κ t r τ).mul (pack τ l) ((model κ t r τ).mul (pack τ h) (pack τ g)) := by
    simp only [pack_mul,he]
  rw [comm,Model.comm,eq,Model.mul_inv_cancel_right,read_pack]

lemma comm_vertical {g h : Elt κ t r} (hg : g.a = 0) (hh : h.a = 0) :
    comm τ g h = central 0 (fun i => heis g h i - heis h g i) :=
  comm_of_op τ (swap_vertical τ hg hh)

lemma comm_time (a : Vec r) {h : Elt κ t r} (hh : h.a = 0) :
    comm τ (translation a) h =
      central (fun i => -Resolution.lin (matrix τ h i) a)
        (fun i => ev (matrix τ h i) (h.B i) 0 (-a)) :=
  comm_of_op τ (swap_time τ a hh)

def unit (s : Slot κ t r) (x : ℝ) := read τ (axis (key τ s) x)

lemma unit_get (s b : Slot κ t r) (x : ℝ) :
    get (unit τ s x) b = if key τ b = key τ s then x else 0 := by rw [unit,read_get]; rfl

lemma unit_time (j : Fin r) (x : ℝ) :
    unit τ (.time j : Slot κ t r) x = translation (axis j x) := by
  apply ext_get
  intro b
  rw [unit_get]
  cases b <;> simp [key,translation,get,axis]

lemma unit_other {s : Slot κ t r} (hs : 0 < priority τ s) (x : ℝ) : (unit τ s x).a = 0 := by
  ext j
  have ht : Slot.time j ≠ s := by rintro rfl; simp [priority] at hs
  change get (unit τ s x) (.time j) = 0
  rw [unit_get]
  simp [key,ht]

lemma unit_comm (a b c : Slot κ t r) (x y : ℝ) :
    (model κ t r τ).comm (axis (key τ a) x) (axis (key τ b) y) (key τ c) =
      get (comm τ (unit τ a x) (unit τ b y)) c := by
  simp [unit,comm]

#print axioms comm_vertical
#print axioms comm_time
end Cyclic.Sharp.Sparse.Shift
