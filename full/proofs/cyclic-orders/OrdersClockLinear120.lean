import OrdersClock120
import OrdersClockLinear

/-! A relation among finitely many recurrent words with fixed
coordinate 1. The differing numerical labels in position 2
are chosen on the separate supports of the words. -/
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

open Cyclic.Orders.Joint.Drift (Space real step weights pick pick_mem)
open NearFour.Slope (Gap)
open NearFour.Metric (Close)

namespace Board.Chosen
variable {p u h r l : ℕ} [Fact (Nat.Prime p)]
  {B : Board p ℝ u h} (Q : Chosen B r l)

set_option maxHeartbeats 1600000 in
theorem linear120 {k d : ℕ} {J : Type} [Fintype J]
    (z : Point (ZMod p)) (hz : Q.D z) (hr : B.length+(B.bits+1)+1 ≤ r)
    (hk : d+(k+2) ≤ B.length) (hJ : Fintype.card J ≤ 2^d)
    (x : J → Ends p) (w : J → Ten → ℤ)
    (hw : ∀ j, Letter B.b B.refs.first.X (x j) (w j))
    (S : J → ZMod p → Prop) (hS : ∀ j, eps k ≤ pr (S j))
    (hl : ∀ j b, S j b → ∀ t, Q.D (x j t,z.2.1,b))
    {W : Submodule ℝ (Vec Q.d)} {R : ℝ}
    (hg : Gap Q.U W R)
    (hR : 3*((2:ℝ)^(B.length+(l+1)+1)+Fintype.card J*(2:ℝ)^(B.length+(l+1)+1)) ≤ R)
    (P : J → ZMod p →+ Space Q.U W)
    (hc : ∀ j t, ∃ v : Menu.Walk (S j) (k+2) t,
      Close (step Q.U W) (2^(B.length+(l+1)+1))
        (real Q.U W (eval (fun b => Q.C 2 b (Slots (x j) (w j) (fun y => B.refs.last.plane.hidden y z.2.1))) v.coeff)-P j t))
    (a : J → ZMod p)
    (he : ∀ i, ∑ j, a j * (B.digits120 z.2.1 (x j) (w j) i : ZMod p) = 0) :
    Drift.linear P a = 0 := by
  let g := fun j b => Q.C 2 b (Slots (x j) (w j) (fun y => B.refs.last.plane.hidden y z.2.1))
  choose c hca using fun j => Cube.pr_exists ((eps_pos _).trans_le (hS j))
  refine Drift.linear_vanish (k:=k+2) hg hR S g P a hc ?_
  intro t v
  rw [← Drift.sum_differences (t:=fun j => a j*t) v c g]
  refine Q.drift120 z hz hr (pick S c) (fun y => c y.1) (fun y => x y.1)
    (fun y => w y.1) (weights v) ((Drift.weights_cost v hJ).trans
      (Nat.pow_le_pow_right (by decide) hk)) (fun y => hw y.1)
    (fun y => hl _ _ (pick_mem c hca y)) (fun y => hl _ _ (hca y.1)) ?_
  intro i
  let Z := fun j => (B.digits120 z.2.1 (x j) (w j) i : ZMod p)
  refine (Drift.sum_field (t:=fun j => a j*t) v c Z).trans ?_
  calc
    _ = (∑ j, a j * Z j) * t := by
      rw [sum_mul]
      exact sum_congr rfl fun _ _ => by ring
    _ = 0 := by rw [show (∑ j, a j * Z j) = 0 from he i,zero_mul]

#print axioms linear120
end Board.Chosen
end Cyclic.Orders.Joint.Response
end
