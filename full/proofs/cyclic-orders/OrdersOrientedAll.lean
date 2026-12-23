import OrdersDrift012
import OrdersDrift021
import OrdersDrift102
import OrdersDrift120
import OrdersDrift201
import OrdersDrift210

/-! The same seed supplies the three response maps and all six
orientations of the difference estimate. In each orientation
the digits depend only on one fixed label and the line word. -/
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
variable {p u h : ℕ} [Fact (Nat.Prime p)] {V : Type}
  [AddCommGroup V] [Module ℝ V] (B : Board p V u h)

theorem ranks (a : ZMod p) :
    Fintype.card (B.Idx012 a) ≤ B.count*(B.n+1) ∧
    Fintype.card (B.Idx021 a) ≤ B.count*(B.n+1) ∧
    Fintype.card (B.Idx102 a) ≤ B.count*(B.n+1) ∧
    Fintype.card (B.Idx120 a) ≤ B.count*(B.n+1) ∧
    Fintype.card (B.Idx201 a) ≤ B.count*(B.n+1) ∧
    Fintype.card (B.Idx210 a) ≤ B.count*(B.n+1) :=
  ⟨B.rank012 a,B.rank021 a,B.rank102 a,B.rank120 a,B.rank201 a,B.rank210 a⟩

#print axioms ranks
end Board
end Cyclic.Orders.Joint.Response
end
