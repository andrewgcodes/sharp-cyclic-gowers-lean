import OrdersVariableDefs
import OrdersDescentNPCost

/-! Vertex evaluation and moment rows for a single assignment of
functions. Split compares three fixed rows before any sampling. -/
noncomputable section
namespace Cyclic.Orders.Agreement.Variable
open Finset
open scoped Classical
set_option autoImplicit false
variable {k : ℕ} {H V : Type} [AddCommGroup H] [AddCommGroup V]

def row (A : Word k → V) (u : Word k) : V :=
  ∑ w : Word k, if u ⊆ w then A w else 0

def eval (A : Word k → H → ℝ) (c : Params k H) : ℝ :=
  ∑ w, A w (slot w c)

def Split (B : Balls V) (D : ℕ) (i : Fin k)
    (A P Q : Word k → V) (u : Word k) : Prop :=
  if i ∈ u then B.near D (row A u - row Q u) ∧
    B.near D (row A u - row P u - row Q (u.erase i))
  else B.near D (row A u - row P u - row Q u)

omit [AddCommGroup H] in
lemma row_apply (A : Word k → H → ℝ) (u : Word k) (x : H) :
    row A u x = ∑ w, if u ⊆ w then A w x else 0 := by
  simp only [row,Finset.sum_apply,ite_apply,Pi.zero_apply]

omit [AddCommGroup H] in
lemma moment_row (A : Params k H → Word k → V) (u : Word k) (c : Params k H) :
    moment A u c = row (A c) u := rfl

end Cyclic.Orders.Agreement.Variable
