import OrdersOrientedAxis0
import OrdersOrientedAxis1
import OrdersOrientedAxis2

/-! At a given label both line directions use a common
alphabet. Requests only depend on the numerical input, so one
nominated witness per input is enough. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open Cube (pr)
open Sharp (eps)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false

open NearFour (Vec Lifts Freiman Separate)
open Menu (eval cost Offer shifted)
open Cyclic.Orders.Joint.Dilation (Seed Covers)
open Denom.Exact (IBox)


namespace Board
variable {p u h N M : ℕ} [Fact (Nat.Prime p)] {V : Type}
  [AddCommGroup V] [Module ℝ V] (B : Board p V u h)

def eligible : Fin 3 → ZMod p → (Fin B.count → V) → Prop :=
  ![B.rowAt,B.colAt,B.lastAt]

def label : Fin 3 → Point (ZMod p) → ZMod p :=
  ![fun y => y.1,fun y => y.2.1,fun y => y.2.2]

def labels : Fin 3 → Finset (Fin B.count → V) :=
  ![Menu.alphabet (B.b+2*B.n) B.refs.row.plane.U,
    Menu.alphabet (B.b+2*B.n) B.refs.col.plane.U,
    Menu.alphabet (B.b+2*B.n) B.refs.last.plane.U]

theorem labels_bound (i : Fin 3) :
    (B.labels i).card ≤ 2^((B.b+2*B.n+2)*B.m) := by
  have h {d : ℕ} (U : Fin d → Fin B.count → V) (hd : d ≤ B.m) :=
    (Menu.alphabet_bound U (B.b+2*B.n)).trans
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hd))
  fin_cases i
  · exact h B.refs.row.plane.U B.refs.row.width
  · exact h B.refs.col.plane.U B.refs.col.width
  exact h B.refs.last.plane.U B.refs.last.width

theorem labels_hit (i : Fin 3) (c : ZMod p) (e : Fin B.count → V)
    (he : B.eligible i c e) : e ∈ B.labels i := by
  fin_cases i
  · exact B.row_alphabet he
  · exact B.col_alphabet he
  exact B.last_alphabet he

theorem requested [NeZero u] (hb : B.Limit N M) (i : Fin 3) (c : ZMod p) (e : Fin B.count → V)
    (he : B.eligible i c e) : B.Request (B.fee N M) (label i) c e := by
  fin_cases i
  · exact B.row_request hb he
  · exact B.col_request hb he
  exact B.last_request hb he

#print axioms labels_bound
#print axioms requested
end Board
end Cyclic.Orders.Joint.Response
end
