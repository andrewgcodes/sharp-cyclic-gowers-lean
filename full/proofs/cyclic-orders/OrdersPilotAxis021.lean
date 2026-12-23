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

def perm021 (H : Type) : Point H ≃ Point H where
  toFun z := (z.1,z.2.2,z.2.1)
  invFun z := (z.1,z.2.2,z.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

def task021 : Pilot.Task (Fin B.count → ℝ) Q.U W (2^(B.length+(l+1)+1+1))
    (B.count*(B.n+1)) (B.b+B.n) k Q.D where
  order := perm021 _
  valid j := Letter B.b B.refs.second.X j.1 j.2
  q := B.refs.last.plane.hidden
  C := Q.C 2
  separate := by
    refine shrink B.refs.last.separate ?_
    rintro y ⟨b,hb⟩
    exact ⟨b,B.live (Q.sub _ hb)⟩
  clocks := X.at021

#print axioms task021
end Board.Chosen.Clocks
end Cyclic.Orders.Joint.Response
end
