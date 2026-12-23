import OrdersResidueFifth
import OrdersCoefficientsFreiman
import Mathlib.LinearAlgebra.Quotient.Basic

/-! The alternating sum along the diagonal is generated,
over the integers, by the separately affine relations. Use
the free group on the finite Boolean grid to fix coefficients
independently of the labels and the ambient group. -/
noncomputable section
namespace Cyclic.Orders.Joint.Corners
open Finset
open Coefficients.Grid (grid Product)
open Cube (pr)
open Menu (eval cost)
open NearFour.Metric (Close)
open Denom.Exact (ev IBox)
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {s k d m n : ℕ} {I H V E : Type}
  [AddCommGroup H] [AddCommGroup V] [NormedAddCommGroup E]



abbrev Nodes (s : ℕ) := Fin s → Word (s+1)
abbrev Lines (s : ℕ) := {t : Nodes s × Fin s × Word (s+1) × Fin (s+1) // t.2.2.2 ∉ t.2.2.1}

def test (f : Nodes s → V) (t : Lines s) :=
  let b := t.val.1
  let i := t.val.2.1
  let w := t.val.2.2.1
  let j := t.val.2.2.2
  f (Function.update b i (insert j w)) + f (Function.update b i ∅) -
    (f (Function.update b i w) + f (Function.update b i {j}))

def diagonal (f : Nodes s → V) := alt (fun w => f (fun _ => w))

lemma map_test (f : Nodes s → V) (L : V →+ H) (t : Lines s) :
    test (L ∘ f) t = L (test f t) := by simp only [test,Function.comp_apply,map_add,map_sub]

lemma map_diagonal (f : Nodes s → V) (L : V →+ H) :
    diagonal (L ∘ f) = L (diagonal f) := by
  simp only [diagonal,alt,Function.comp_apply,map_sum,map_zsmul]

theorem zero (f : Nodes s → V) (ht : ∀ t, test f t = 0) : diagonal f = 0 := by
  apply Completion.low_self.mp
  apply Coefficients.Grid.diagonal
  intro b i w j hj
  exact sub_eq_zero.mp (ht ⟨(b,i,w,j),hj⟩)

#print axioms zero
end Cyclic.Orders.Joint.Corners
end
