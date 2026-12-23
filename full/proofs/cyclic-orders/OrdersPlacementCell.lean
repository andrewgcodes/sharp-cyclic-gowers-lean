import OrdersSeedPrime

/-! Separate the integer row acting on lifted clocks from
the small remainder that determines the last floor. The
new floor has exactly the original fractional part. -/
noncomputable section
namespace Cyclic.Orders.Joint.Placement
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
open Nil (Vec)
variable {m n : ℕ} {R x y : Vec m} {c s t δ : ℝ}


def row (R x : Vec m) := ∑ j, R j * x j

def roundedRow (R x : Vec m) := ∑ j, (round (R j) : ℝ) * x j

def residual (R x : Vec m) := ∑ j, (R j - (round (R j) : ℝ)) * x j

def cut (R x : Vec m) (c s : ℝ) := residual R x + s + c

def Lift (R x : Vec m) (s : ℝ) := ∃ a : ℤ, roundedRow R x - s = a

lemma split_row (R x : Vec m) :
    residual R x = row R x - roundedRow R x := by
  simp only [residual,row,roundedRow,sub_mul,sum_sub_distrib]

lemma split_cut (R x : Vec m) (c s : ℝ) :
    row R x + c = cut R x c s + (roundedRow R x - s) := by
  rw [cut,split_row]
  ring

theorem Lift.address (h : Lift R x s) (c : ℝ) :
    (⌊row R x + c⌋ : ℝ) = roundedRow R x - s + (⌊cut R x c s⌋ : ℝ) := by
  obtain ⟨a,ha⟩ := h
  rw [split_cut R x c s,ha,Int.floor_add_intCast,Int.cast_add,add_comm]

theorem Lift.fraction (h : Lift R x s) (c : ℝ) :
    Int.fract (row R x + c) = Int.fract (cut R x c s) := by
  obtain ⟨a,ha⟩ := h
  rw [split_cut R x c s,ha,Int.fract_add_intCast]

#print axioms split_row
#print axioms split_cut
#print axioms Lift.address
#print axioms Lift.fraction

end Cyclic.Orders.Joint.Placement
end
