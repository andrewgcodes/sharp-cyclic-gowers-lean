import OrdersOrientedBridge

/-! Fix coordinate 2 and compare the two responses on a line
varying in coordinate 0. -/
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

def sum210 (a b : ZMod p) (x : Ends p) (w : Ten → ℤ) :=
  eval (fun j => B.F (x j,b,a)) w

def replica210 (a b : ZMod p) (x : Ends p) (w : Ten → ℤ) (i : Fin B.count) :=
  eval (fun j => B.F ((x j,b,a) + B.v i)) w

set_option maxHeartbeats 800000 in
theorem identity210 (a b : ZMod p) (x : Ends p) (w : Ten → ℤ)
    (hw : Letter B.b B.refs.first.X x w) (hl : ∀ j, B.refs.live (x j,b,a)) :
    ∀ i, B.sum210 a b x w - Slots x w (fun y => B.refs.last.plane.hidden y b) i - Slots x w (fun y => B.refs.col.plane.hidden y a) i =
      B.replica210 a b x w i := by
  obtain ⟨_,h0,hx⟩ := hw
  obtain ⟨_,h₁,h₂,_,_⟩ := B.refs.first.zeros x w
    (fun j _ => ⟨(b,a),B.refs.subset _ (hl j)⟩) h0 hx
  have e2 : Slots x w (fun y => B.refs.last.plane.hidden y b) = eval (fun j => B.T (x j) b) w := by
    rw [← slots_flip,Slots,B.refs.last.plane.transpose.projection b x w h₂]
    rfl
  have e1 : Slots x w (fun y => B.refs.col.plane.hidden y a) = eval (fun j => B.S (x j) a) w := by
    rw [← slots_flip,Slots,B.refs.col.plane.transpose.projection a x w h₁]
    rfl
  intro i
  rw [e2,e1]
  refine raw w h0 (fun j => B.F (x j,b,a)) (fun i j => B.F ((x j,b,a)+B.v i))
    (fun j => B.T (x j) b) (fun j => B.S (x j) a) (B.R b a) ?_ i
  intro j i
  rw [B.identity _ (B.live (hl j)) i]
  abel

namespace Chosen
variable {B} (Q : Chosen B r l)

set_option maxHeartbeats 800000 in
theorem split210 (hd : B.bits+2 ≤ r) (a b : ZMod p) (x : Ends p) (w : Ten → ℤ)
    (hw : Letter B.b B.refs.first.X x w) (hl : ∀ j, Q.D (x j,b,a)) :
    IBox l Q.U (B.sum210 a b x w - Q.C 2 a (Slots x w (fun y => B.refs.last.plane.hidden y b)) - Q.C 1 b (Slots x w (fun y => B.refs.col.plane.hidden y a))) := by
  have hs (j) := Q.sub _ (hl j)
  let z := (x 0,b,a)
  have hz : Q.D z := hl 0
  have e₁ : B.lastAt a (Slots x w (fun y => B.refs.last.plane.hidden y b)) := Or.inr ⟨b,x,w,hw,hs,rfl⟩
  have e₂ : B.colAt b (Slots x w (fun y => B.refs.col.plane.hidden y a)) := Or.inr ⟨a,x,w,hw,hs,rfl⟩
  refine split_signal (Q.common z hz) hd (B.identity210 a b x w hw hs) ?_
    (Q.offered z hz 2 (Slots x w (fun y => B.refs.last.plane.hidden y b)) e₁ z (hs 0) rfl)
    (Q.offered z hz 1 (Slots x w (fun y => B.refs.col.plane.hidden y a)) e₂ z (hs 0) rfl)
  intro i
  obtain ⟨hc,h0,hx⟩ := hw
  obtain ⟨ht,_⟩ := B.refs.first.zeros x w
    (fun j _ => ⟨(b,a),B.refs.subset _ (hs j)⟩) h0 hx
  exact (B.valid Q.σ (z+B.v i)).third.2.lines x w hc h0 ht (B.v i).1
    (fun j _ => B.shift _ (B.live (hs j)) i)

#print axioms split210
end Chosen
end Board
end Cyclic.Orders.Joint.Response
end
