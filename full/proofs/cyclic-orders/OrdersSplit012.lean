import OrdersOrientedBridge

/-! Fix coordinate 0 and compare the two responses on a line
varying in coordinate 2. -/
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

def sum012 (a b : ZMod p) (x : Ends p) (w : Ten → ℤ) :=
  eval (fun j => B.F (a,b,x j)) w

def replica012 (a b : ZMod p) (x : Ends p) (w : Ten → ℤ) (i : Fin B.count) :=
  eval (fun j => B.F ((a,b,x j) + B.v i)) w

set_option maxHeartbeats 800000 in
theorem identity012 (a b : ZMod p) (x : Ends p) (w : Ten → ℤ)
    (hw : Letter B.b B.refs.third.X x w) (hl : ∀ j, B.refs.live (a,b,x j)) :
    ∀ i, B.sum012 a b x w - Slots x w (B.refs.row.plane.hidden b) i - Slots x w (B.refs.col.plane.hidden a) i =
      B.replica012 a b x w i := by
  obtain ⟨_,h0,hx⟩ := hw
  obtain ⟨_,h₁,h₂,_,_⟩ := B.refs.third.zeros x w
    (fun j _ => ⟨(a,b),B.refs.subset _ (hl j)⟩) h0 hx
  have e0 : Slots x w (B.refs.row.plane.hidden b) = eval (fun j => B.R b (x j)) w := by
    rw [Slots,B.refs.row.plane.projection b x w h₁]
    rfl
  have e1 : Slots x w (B.refs.col.plane.hidden a) = eval (fun j => B.S a (x j)) w := by
    rw [Slots,B.refs.col.plane.projection a x w h₂]
    rfl
  intro i
  rw [e0,e1]
  refine raw w h0 (fun j => B.F (a,b,x j)) (fun i j => B.F ((a,b,x j)+B.v i))
    (fun j => B.R b (x j)) (fun j => B.S a (x j)) (B.T a b) ?_ i
  intro j i
  rw [B.identity _ (B.live (hl j)) i]

namespace Chosen
variable {B} (Q : Chosen B r l)

set_option maxHeartbeats 800000 in
theorem split012 (hd : B.bits+2 ≤ r) (a b : ZMod p) (x : Ends p) (w : Ten → ℤ)
    (hw : Letter B.b B.refs.third.X x w) (hl : ∀ j, Q.D (a,b,x j)) :
    IBox l Q.U (B.sum012 a b x w - Q.C 0 a (Slots x w (B.refs.row.plane.hidden b)) - Q.C 1 b (Slots x w (B.refs.col.plane.hidden a))) := by
  have hs (j) := Q.sub _ (hl j)
  let z := (a,b,x 0)
  have hz : Q.D z := hl 0
  have e₁ : B.rowAt a (Slots x w (B.refs.row.plane.hidden b)) := Or.inl ⟨b,x,w,hw,hs,rfl⟩
  have e₂ : B.colAt b (Slots x w (B.refs.col.plane.hidden a)) := Or.inl ⟨a,x,w,hw,hs,rfl⟩
  refine split_signal (Q.common z hz) hd (B.identity012 a b x w hw hs) ?_
    (Q.offered z hz 0 (Slots x w (B.refs.row.plane.hidden b)) e₁ z (hs 0) rfl)
    (Q.offered z hz 1 (Slots x w (B.refs.col.plane.hidden a)) e₂ z (hs 0) rfl)
  intro i
  obtain ⟨hc,h0,hx⟩ := hw
  obtain ⟨ht,_⟩ := B.refs.third.zeros x w
    (fun j _ => ⟨(a,b),B.refs.subset _ (hs j)⟩) h0 hx
  exact (B.valid Q.σ (z+B.v i)).first.1.lines x w hc h0 ht (B.v i).2.2
    (fun j _ => B.shift _ (B.live (hs j)) i)

#print axioms split012
end Chosen
end Board
end Cyclic.Orders.Joint.Response
end
