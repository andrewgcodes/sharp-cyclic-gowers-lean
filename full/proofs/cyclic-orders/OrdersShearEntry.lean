import OrdersShearCount
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Under translation, an occupied slot can be kept or
replaced by the corresponding scalar shift. A missing slot
remains missing. This gives the one-slot addition law. -/
noncomputable section
namespace Cyclic.Orders.Joint.Shear
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {k r i j n A : ℕ}


abbrev Shifts (k r : ℕ) := Fin k → Fin r → ℝ

def piece (t : Fin r → ℝ) : Option (Fin r) → Option (Fin r) → ℝ
  | none, none => 1
  | none, some _ => 0
  | some a, none => t a
  | some a, some b => if a = b then 1 else 0

lemma piece_self (t : Fin r → ℝ) (a : Option (Fin r)) : piece t a a = 1 := by
  cases a <;> simp [piece]

lemma piece_zero (a b : Option (Fin r)) :
    piece 0 a b = if a = b then 1 else 0 := by
  cases a <;> cases b <;> simp [piece]

theorem piece_add (t u : Fin r → ℝ) (a c : Option (Fin r)) :
    piece (t+u) a c = ∑ b, piece t a b * piece u b c := by
  rw [Fintype.sum_option]
  cases a <;> cases c <;>
    simp [piece,ite_mul,mul_ite]

def entry (t : Shifts k r) (a b : Address k r) : ℝ :=
  ∏ j, piece (t j) (a j) (b j)

lemma entry_self (t : Shifts k r) (a : Address k r) : entry t a a = 1 := by
  simp only [entry,piece_self,prod_const_one]

theorem entry_zero (a b : Address k r) :
    entry 0 a b = if a = b then 1 else 0 := by
  by_cases h : a = b
  · rw [if_pos h,h,entry_self]
  rw [if_neg h]
  obtain ⟨j,hj⟩ := Function.ne_iff.mp h
  exact prod_eq_zero (mem_univ j) (by rw [Pi.zero_apply,piece_zero,if_neg hj])

#print axioms piece_self
#print axioms piece_zero
#print axioms piece_add
#print axioms entry_self
#print axioms entry_zero

end Cyclic.Orders.Joint.Shear
end
