import OrdersNearFourDefs
import OrdersDenomMatrixRaw
import OrdersShortRaw
import Mathlib.Tactic.DeriveFintype

/-! A sparse matrix pattern, with a two-sided ideal of entries that
can vary independently at the sample sites. Rows have higher weight
than columns. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open scoped Classical Matrix
set_option autoImplicit false

structure Pattern (ι : Type) where
  wt : ι → ℕ
  bound : ∀ i, wt i ≤ 3
  edge : ι → ι → Prop
  mark : ι → ι → Prop
  drop : ∀ {i j}, edge i j → wt j < wt i
  trans : ∀ {i j k}, edge i j → edge j k → edge i k
  sub : ∀ {i j}, mark i j → edge i j
  left : ∀ {i j k}, edge i j → mark j k → mark i k
  right : ∀ {i j k}, mark i j → edge j k → mark i k

namespace Pattern
variable {ι : Type} (P : Pattern ι)

abbrev Edge := {z : ι × ι // P.edge z.1 z.2}
abbrev Marked := {z : ι × ι // P.mark z.1 z.2}

lemma ne {i j : ι} (h : P.edge i j) : i ≠ j := ne_of_apply_ne P.wt (P.drop h).ne'

structure Valid [DecidableEq ι] (m : ℕ) (M : Fin m → Matrix ι ι ℝ) : Prop where
  off : ∀ t i j, ¬ P.edge i j → M t i j = if i = j then 1 else 0
  shared : ∀ t u i j, ¬ P.mark i j → M t i j = M u i j

abbrev Slot (m : ℕ) [NeZero m] :=
  {z : Fin m × ι × ι // P.edge z.2.1 z.2.2 ∧ (P.mark z.2.1 z.2.2 ∨ z.1 = 0)}

def dim [Fintype ι] (m : ℕ) [NeZero m] := Fintype.card (P.Slot m)

end Pattern

inductive Letter (r s : ℕ)
  | base
  | x (i : Fin r)
  | y (j : Fin s)
  | pair (i j : Fin r)
  | last
  deriving DecidableEq, Fintype

namespace Letter
variable {r s : ℕ}

def wt : Letter r s → ℕ
  | base => 0
  | x _ => 1
  | y _ | pair _ _ => 2
  | last => 3

def edge : Letter r s → Letter r s → Prop
  | x _, base => True
  | y _, base | y _, x _ => True
  | pair _ _, base => True
  | pair i j, x l => l=i ∨ l=j
  | last, base | last, x _ | last, y _ | last, pair _ _ => True
  | _, _ => False

def mark : Letter r s → Letter r s → Prop
  | y _, base | last, base | last, x _ => True
  | _, _ => False

end Letter

def shear (r s : ℕ) : Pattern (Letter r s) where
  wt := Letter.wt
  bound := by intro i; cases i <;> simp [Letter.wt]
  edge := Letter.edge
  mark := Letter.mark
  drop := by intro i j; cases i <;> cases j <;> simp [Letter.wt,Letter.edge]
  trans := by intro i j k; cases i <;> cases j <;> cases k <;> simp [Letter.edge]
  sub := by intro i j; cases i <;> cases j <;> simp [Letter.edge,Letter.mark]
  left := by intro i j k; cases i <;> cases j <;> cases k <;> simp [Letter.edge,Letter.mark]
  right := by intro i j k; cases i <;> cases j <;> cases k <;> simp [Letter.edge,Letter.mark]

#print axioms shear
end Cyclic.Orders.NearFour
end
