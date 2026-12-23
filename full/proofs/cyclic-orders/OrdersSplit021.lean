import OrdersOrientedBridge

/-! Fix coordinate 0 and compare the two responses on a line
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

def sum021 (a b : ZMod p) (x : Ends p) (w : Ten → ℤ) :=
  eval (fun j => B.F (a,x j,b)) w

def replica021 (a b : ZMod p) (x : Ends p) (w : Ten → ℤ) (i : Fin B.count) :=
  eval (fun j => B.F ((a,x j,b) + B.v i)) w

set_option maxHeartbeats 800000 in
theorem identity021 (a b : ZMod p) (x : Ends p) (w : Ten → ℤ)
    (hw : Letter B.b B.refs.second.X x w) (hl : ∀ j, B.refs.live (a,x j,b)) :
    ∀ i, B.sum021 a b x w - Slots x w (fun y => B.refs.row.plane.hidden y b) i - Slots x w (B.refs.last.plane.hidden a) i =
      B.replica021 a b x w i := by
  obtain ⟨_,h0,hx⟩ := hw
  obtain ⟨_,h₁,h₂,_,_⟩ := B.refs.second.zeros x w
    (fun j _ => ⟨(b,a),B.refs.subset _ (hl j)⟩) h0 hx
  have e0 : Slots x w (fun y => B.refs.row.plane.hidden y b) = eval (fun j => B.R (x j) b) w := by
    rw [← slots_flip,Slots,B.refs.row.plane.transpose.projection b x w h₁]
    rfl
  have e2 : Slots x w (B.refs.last.plane.hidden a) = eval (fun j => B.T a (x j)) w := by
    rw [Slots,B.refs.last.plane.projection a x w h₂]
    rfl
  intro i
  rw [e0,e2]
  refine raw w h0 (fun j => B.F (a,x j,b)) (fun i j => B.F ((a,x j,b)+B.v i))
    (fun j => B.R (x j) b) (fun j => B.T a (x j)) (B.S a b) ?_ i
  intro j i
  rw [B.identity _ (B.live (hl j)) i]
  abel

namespace Chosen
variable {B} (Q : Chosen B r l)

set_option maxHeartbeats 800000 in
theorem split021 (hd : B.bits+2 ≤ r) (a b : ZMod p) (x : Ends p) (w : Ten → ℤ)
    (hw : Letter B.b B.refs.second.X x w) (hl : ∀ j, Q.D (a,x j,b)) :
    IBox l Q.U (B.sum021 a b x w - Q.C 0 a (Slots x w (fun y => B.refs.row.plane.hidden y b)) - Q.C 2 b (Slots x w (B.refs.last.plane.hidden a))) := by
  have hs (j) := Q.sub _ (hl j)
  let z := (a,x 0,b)
  have hz : Q.D z := hl 0
  have e₁ : B.rowAt a (Slots x w (fun y => B.refs.row.plane.hidden y b)) := Or.inr ⟨b,x,w,hw,hs,rfl⟩
  have e₂ : B.lastAt b (Slots x w (B.refs.last.plane.hidden a)) := Or.inl ⟨a,x,w,hw,hs,rfl⟩
  refine split_signal (Q.common z hz) hd (B.identity021 a b x w hw hs) ?_
    (Q.offered z hz 0 (Slots x w (fun y => B.refs.row.plane.hidden y b)) e₁ z (hs 0) rfl)
    (Q.offered z hz 2 (Slots x w (B.refs.last.plane.hidden a)) e₂ z (hs 0) rfl)
  intro i
  obtain ⟨hc,h0,hx⟩ := hw
  obtain ⟨ht,_⟩ := B.refs.second.zeros x w
    (fun j _ => ⟨(b,a),B.refs.subset _ (hs j)⟩) h0 hx
  exact (B.valid Q.σ (z+B.v i)).first.2.lines x w hc h0 ht (B.v i).2.1
    (fun j _ => B.shift _ (B.live (hs j)) i)

#print axioms split021
end Chosen
end Board
end Cyclic.Orders.Joint.Response
end
