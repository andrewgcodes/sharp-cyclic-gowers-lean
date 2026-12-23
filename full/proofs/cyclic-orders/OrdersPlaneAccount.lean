import OrdersPlaneLinearSequence

/-! One bound for the scale, cutoff, retained mass and entries.
The budget is fixed before choosing either historical word
horizon, the relation horizon, or the recurrence threshold. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response.Return.Anchored.Plan
open Sharp (eps)
open Cyclic.Orders.Joint.Scale (remaining AffineAt)
open Cyclic.Orders.Joint.Response.Board.Chosen.Clocks (probeCost)
open scoped Classical BigOperators
set_option autoImplicit false
variable {B H u v N K t b : ℕ}

def extra (N : ℕ) := 3025*N+15
def totalCost (B u v : ℕ) :=
  let N := top B u v
  let R := sequence B u v 1 le_rfl
  R.price (extra N) + extra N + N

theorem account (B u v : ℕ) (hH : 1 ≤ H) :
    let M := sequence B u v H hH
    let N := top B u v
    let l := extra N*H+M.bits
    let j := totalCost B u v*H
    3025*(N*H)+8*H+7+M.bits ≤ l ∧ N*H+M.cut ≤ j ∧
    l ≤ j ∧ M.third.output ≤ j ∧
    M.first.scale ≤ j ∧ M.second.scale ≤ j ∧ M.third.scale ≤ j ∧
    M.first.width l ≤ j ∧ M.second.width l ≤ j ∧ M.third.width l ≤ j := by
  intro M N l j
  have hu : M.price (extra N*H) ≤ (sequence B u v 1 le_rfl).price (extra N)*H :=
    Sequence.linear B u v (extra N) hH
  have hj : j = (sequence B u v 1 le_rfl).price (extra N)*H + extra N*H + N*H := by
    unfold j totalCost
    rw [add_mul,add_mul]
  have he : 3025*(N*H)+8*H+7 ≤ extra N*H := by
    rw [extra,add_mul,mul_assoc]
    omega
  unfold Sequence.price at hu hj
  unfold l
  omega

#print axioms account
end Cyclic.Orders.Joint.Response.Return.Anchored.Plan
end
