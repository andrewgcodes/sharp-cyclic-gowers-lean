import OrdersOrientedBridge

/-! Fix coordinate 1 and compare the two responses on a line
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

def sum102 (a b : ZMod p) (x : Ends p) (w : Ten → ℤ) :=
  eval (fun j => B.F (b,a,x j)) w

def replica102 (a b : ZMod p) (x : Ends p) (w : Ten → ℤ) (i : Fin B.count) :=
  eval (fun j => B.F ((b,a,x j) + B.v i)) w

set_option maxHeartbeats 800000 in
theorem identity102 (a b : ZMod p) (x : Ends p) (w : Ten → ℤ)
    (hw : Letter B.b B.refs.third.X x w) (hl : ∀ j, B.refs.live (b,a,x j)) :
    ∀ i, B.sum102 a b x w - Slots x w (B.refs.col.plane.hidden b) i - Slots x w (B.refs.row.plane.hidden a) i =
      B.replica102 a b x w i := by
  obtain ⟨_,h0,hx⟩ := hw
  obtain ⟨_,h₁,h₂,_,_⟩ := B.refs.third.zeros x w
    (fun j _ => ⟨(b,a),B.refs.subset _ (hl j)⟩) h0 hx
  have e1 : Slots x w (B.refs.col.plane.hidden b) = eval (fun j => B.S b (x j)) w := by
    rw [Slots,B.refs.col.plane.projection b x w h₂]
    rfl
  have e0 : Slots x w (B.refs.row.plane.hidden a) = eval (fun j => B.R a (x j)) w := by
    rw [Slots,B.refs.row.plane.projection a x w h₁]
    rfl
  intro i
  rw [e1,e0]
  refine raw w h0 (fun j => B.F (b,a,x j)) (fun i j => B.F ((b,a,x j)+B.v i))
    (fun j => B.S b (x j)) (fun j => B.R a (x j)) (B.T b a) ?_ i
  intro j i
  rw [B.identity _ (B.live (hl j)) i]
  abel

namespace Chosen
variable {B} (Q : Chosen B r l)

set_option maxHeartbeats 800000 in
theorem split102 (hd : B.bits+2 ≤ r) (a b : ZMod p) (x : Ends p) (w : Ten → ℤ)
    (hw : Letter B.b B.refs.third.X x w) (hl : ∀ j, Q.D (b,a,x j)) :
    IBox l Q.U (B.sum102 a b x w - Q.C 1 a (Slots x w (B.refs.col.plane.hidden b)) - Q.C 0 b (Slots x w (B.refs.row.plane.hidden a))) := by
  have hs (j) := Q.sub _ (hl j)
  let z := (b,a,x 0)
  have hz : Q.D z := hl 0
  have e₁ : B.colAt a (Slots x w (B.refs.col.plane.hidden b)) := Or.inl ⟨b,x,w,hw,hs,rfl⟩
  have e₂ : B.rowAt b (Slots x w (B.refs.row.plane.hidden a)) := Or.inl ⟨a,x,w,hw,hs,rfl⟩
  refine split_signal (Q.common z hz) hd (B.identity102 a b x w hw hs) ?_
    (Q.offered z hz 1 (Slots x w (B.refs.col.plane.hidden b)) e₁ z (hs 0) rfl)
    (Q.offered z hz 0 (Slots x w (B.refs.row.plane.hidden a)) e₂ z (hs 0) rfl)
  intro i
  obtain ⟨hc,h0,hx⟩ := hw
  obtain ⟨ht,_⟩ := B.refs.third.zeros x w
    (fun j _ => ⟨(b,a),B.refs.subset _ (hs j)⟩) h0 hx
  exact (B.valid Q.σ (z+B.v i)).second.2.lines x w hc h0 ht (B.v i).2.2
    (fun j _ => B.shift _ (B.live (hs j)) i)

#print axioms split102
end Chosen
end Board
end Cyclic.Orders.Joint.Response
end
