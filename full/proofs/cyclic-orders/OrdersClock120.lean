import OrdersDriftExtract

/-! A clock for the 120 ordering of a recurrent letter. The
support may be any dense subset of the occupied labels. -/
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

open Cyclic.Orders.Joint.Drift (Space Flat real step)
open NearFour.Slope (Gap)
open NearFour.Metric (Close)

namespace Board.Chosen
variable {p u h r l : ℕ} [Fact (Nat.Prime p)]
  {B : Board p ℝ u h} (Q : Chosen B r l)

set_option maxHeartbeats 1200000 in
theorem clock120 {k : ℕ} (hr : B.length+(B.bits+1)+1 ≤ r)
    (hk : k+4 ≤ B.length) (hp : 2^(k+1) ≤ p) (a : ZMod p)
    (x : Ends p) (w : Ten → ℤ) (hw : Letter B.b B.refs.first.X x w)
    (S : ZMod p → Prop) (hS : eps k ≤ pr S) (hl : ∀ b, S b → ∀ j, Q.D (x j,a,b))
    {W : Submodule ℝ (Vec Q.d)} {R : ℝ}
    (hg : Gap Q.U W R) (hR : 4*(2:ℝ)^(B.length+(l+1)+1) ≤ R) :
    let g := fun b => Q.C 2 b (Slots x w (fun y => B.refs.last.plane.hidden y a))
    ∃ P : ZMod p →+ Space Q.U W,
      (∀ b b', S b → S b' →
        Close (step Q.U W) (2^(B.length+(l+1)+1+1)) (real Q.U W (g b-g b')-P (b-b'))) ∧
      ∀ t, ∃ v : Menu.Walk S (k+2) t,
        Close (step Q.U W) (2^(B.length+(l+1)+1)) (real Q.U W (eval g v.coeff)-P t) := by
  let g := fun b => Q.C 2 b (Slots x w (fun y => B.refs.last.plane.hidden y a))
  obtain ⟨c,hc⟩ := Cube.pr_exists ((eps_pos _).trans_le hS)
  refine Drift.clock hg hR hS hp (Drift.flat_of_differences g c hc ?_)
  intro v hv b hb he
  exact Q.drift120 (x 0,a,c) (hl c hc 0) hr b (fun _ => c)
    (fun _ => x) (fun _ => w) v
    (hv.trans (Nat.pow_le_pow_right (by decide) hk)) (fun _ => hw)
    (fun j => hl _ (hb j)) (fun _ => hl c hc)
    (fun t => he (B.digits120 a x w t : ZMod p))

#print axioms clock120
end Board.Chosen
end Cyclic.Orders.Joint.Response
end
