import OrdersPilotTasks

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

namespace Board.Chosen.Clocks
variable {p u h r l k : ℕ} [Fact (Nat.Prime p)] {B : Board p ℝ u h}
  {Q : Chosen B r l} {W : Submodule ℝ (Vec Q.d)} (X : Q.Clocks W k)

def perm210 (H : Type) : Point H ≃ Point H where
  toFun z := (z.2.2,z.2.1,z.1)
  invFun z := (z.2.2,z.2.1,z.1)
  left_inv _ := rfl
  right_inv _ := rfl

def task210 : Pilot.Task (Fin B.count → ℝ) Q.U W (2^(B.length+(l+1)+1+1))
    (B.count*(B.n+1)) (B.b+B.n) k Q.D where
  order := perm210 _
  valid j := Letter B.b B.refs.first.X j.1 j.2
  q := fun a x => B.refs.col.plane.hidden x a
  C := Q.C 1
  separate := by
    refine shrink (D:=(sndDom B.E) ∘ Prod.swap) ⟨B.refs.col.separate.2,B.refs.col.separate.1⟩ ?_
    rintro y ⟨b,hb⟩
    exact ⟨b,B.live (Q.sub _ hb)⟩
  clocks := X.at210

#print axioms task210
end Board.Chosen.Clocks
end Cyclic.Orders.Joint.Response
end
