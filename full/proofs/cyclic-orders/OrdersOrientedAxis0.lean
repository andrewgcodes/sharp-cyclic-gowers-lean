import OrdersOriented012
import OrdersOriented021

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
variable {p u h N M : ℕ} [Fact (Nat.Prime p)] {V : Type}
  [AddCommGroup V] [Module ℝ V] (B : Board p V u h)

def rowAt (c : ZMod p) (e : Fin B.count → V) :=
  (∃ (a : ZMod p) (x : Ends p) (w : Ten → ℤ), Letter B.b B.refs.third.X x w ∧
    (∀ j, B.refs.live (c,a,x j)) ∧ e = Slots x w (B.refs.row.plane.hidden a)) ∨
  (∃ (a : ZMod p) (x : Ends p) (w : Ten → ℤ), Letter B.b B.refs.second.X x w ∧
    (∀ j, B.refs.live (c,x j,a)) ∧ e = Slots x w (fun z => B.refs.row.plane.hidden z a))

theorem row_alphabet {c : ZMod p} {e : Fin B.count → V} (he : B.rowAt c e) :
    e ∈ Menu.alphabet (B.b+2*B.n) B.refs.row.plane.U := by
  rcases he with ⟨a,x,w,⟨hw,h0,hx⟩,hl,rfl⟩|⟨a,x,w,⟨hw,h0,hx⟩,hl,rfl⟩
  · obtain ⟨_,hy,_,_,_⟩ := B.refs.third.zeros x w
      (fun j _ => ⟨(c,a),B.refs.subset _ (hl j)⟩) h0 hx
    rw [Slots,B.refs.row.plane.projection a x w hy]
    exact B.refs.row.plane.right_letters a x w hw (fun j _ => ⟨c,B.live (hl j)⟩) hy
  obtain ⟨_,hy,_,_,_⟩ := B.refs.second.zeros x w
    (fun j _ => ⟨(a,c),B.refs.subset _ (hl j)⟩) h0 hx
  rw [← slots_flip,Slots,B.refs.row.plane.transpose.projection a x w hy]
  exact B.refs.row.plane.transpose.right_letters a x w hw (fun j _ => ⟨c,B.live (hl j)⟩) hy

theorem row_request [NeZero u] (hb : B.Limit N M)
    {c : ZMod p} {e : Fin B.count → V} (he : B.rowAt c e) :
    B.Request (B.fee N M) (fun y => y.1) c e := by
  rcases he with ⟨a,x,w,hw,hl,rfl⟩|⟨a,x,w,hw,hl,rfl⟩
  · exact B.offer012 hb _ _ _ _ hw hl
  exact B.offer021 hb _ _ _ _ hw hl

#print axioms row_alphabet
#print axioms row_request
end Board
end Cyclic.Orders.Joint.Response
end
