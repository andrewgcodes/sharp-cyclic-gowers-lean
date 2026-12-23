import OrdersOrientedBridge

/-! Fix coordinate 2 and compare the two responses on a line
varying in coordinate 1. -/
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
variable {p u h r l : ℕ} [Fact (Nat.Prime p)] {V : Type}
  [AddCommGroup V] [Module ℝ V] (B : Board p V u h)

def sum201 (a b : ZMod p) (x : Ends p) (w : Ten → ℤ) :=
  eval (fun j => B.F (b,x j,a)) w

def replica201 (a b : ZMod p) (x : Ends p) (w : Ten → ℤ) (i : Fin B.count) :=
  eval (fun j => B.F ((b,x j,a) + B.v i)) w

set_option maxHeartbeats 800000 in
theorem identity201 (a b : ZMod p) (x : Ends p) (w : Ten → ℤ)
    (hw : Letter B.b B.refs.second.X x w) (hl : ∀ j, B.refs.live (b,x j,a)) :
    ∀ i, B.sum201 a b x w - Slots x w (B.refs.last.plane.hidden b) i - Slots x w (fun y => B.refs.row.plane.hidden y a) i =
      B.replica201 a b x w i := by
  obtain ⟨_,h0,hx⟩ := hw
  obtain ⟨_,h₁,h₂,_,_⟩ := B.refs.second.zeros x w
    (fun j _ => ⟨(a,b),B.refs.subset _ (hl j)⟩) h0 hx
  have e2 : Slots x w (B.refs.last.plane.hidden b) = eval (fun j => B.T b (x j)) w := by
    rw [Slots,B.refs.last.plane.projection b x w h₂]
    rfl
  have e0 : Slots x w (fun y => B.refs.row.plane.hidden y a) = eval (fun j => B.R (x j) a) w := by
    rw [← slots_flip,Slots,B.refs.row.plane.transpose.projection a x w h₁]
    rfl
  intro i
  rw [e2,e0]
  refine raw w h0 (fun j => B.F (b,x j,a)) (fun i j => B.F ((b,x j,a)+B.v i))
    (fun j => B.T b (x j)) (fun j => B.R (x j) a) (B.S b a) ?_ i
  intro j i
  rw [B.identity _ (B.live (hl j)) i]
  abel

namespace Chosen
variable {B} (Q : Chosen B r l)

set_option maxHeartbeats 800000 in
theorem split201 (hd : B.bits+2 ≤ r) (a b : ZMod p) (x : Ends p) (w : Ten → ℤ)
    (hw : Letter B.b B.refs.second.X x w) (hl : ∀ j, Q.D (b,x j,a)) :
    IBox l Q.U (B.sum201 a b x w - Q.C 2 a (Slots x w (B.refs.last.plane.hidden b)) - Q.C 0 b (Slots x w (fun y => B.refs.row.plane.hidden y a))) := by
  have hs (j) := Q.sub _ (hl j)
  let z := (b,x 0,a)
  have hz : Q.D z := hl 0
  have e₁ : B.lastAt a (Slots x w (B.refs.last.plane.hidden b)) := Or.inl ⟨b,x,w,hw,hs,rfl⟩
  have e₂ : B.rowAt b (Slots x w (fun y => B.refs.row.plane.hidden y a)) := Or.inr ⟨a,x,w,hw,hs,rfl⟩
  refine split_signal (Q.common z hz) hd (B.identity201 a b x w hw hs) ?_
    (Q.offered z hz 2 (Slots x w (B.refs.last.plane.hidden b)) e₁ z (hs 0) rfl)
    (Q.offered z hz 0 (Slots x w (fun y => B.refs.row.plane.hidden y a)) e₂ z (hs 0) rfl)
  intro i
  obtain ⟨hc,h0,hx⟩ := hw
  obtain ⟨ht,_⟩ := B.refs.second.zeros x w
    (fun j _ => ⟨(a,b),B.refs.subset _ (hs j)⟩) h0 hx
  exact (B.valid Q.σ (z+B.v i)).third.1.lines x w hc h0 ht (B.v i).2.1
    (fun j _ => B.shift _ (B.live (hs j)) i)

#print axioms split201
end Chosen
end Board
end Cyclic.Orders.Joint.Response
end
