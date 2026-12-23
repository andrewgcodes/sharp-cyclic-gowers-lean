import OrdersOriented102
import OrdersOriented120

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

def colAt (c : ZMod p) (e : Fin B.count → V) :=
  (∃ (a : ZMod p) (x : Ends p) (w : Ten → ℤ), Letter B.b B.refs.third.X x w ∧
    (∀ j, B.refs.live (a,c,x j)) ∧ e = Slots x w (B.refs.col.plane.hidden a)) ∨
  (∃ (a : ZMod p) (x : Ends p) (w : Ten → ℤ), Letter B.b B.refs.first.X x w ∧
    (∀ j, B.refs.live (x j,c,a)) ∧ e = Slots x w (fun z => B.refs.col.plane.hidden z a))

theorem col_alphabet {c : ZMod p} {e : Fin B.count → V} (he : B.colAt c e) :
    e ∈ Menu.alphabet (B.b+2*B.n) B.refs.col.plane.U := by
  rcases he with ⟨a,x,w,⟨hw,h0,hx⟩,hl,rfl⟩|⟨a,x,w,⟨hw,h0,hx⟩,hl,rfl⟩
  · obtain ⟨_,_,hy,_,_⟩ := B.refs.third.zeros x w
      (fun j _ => ⟨(a,c),B.refs.subset _ (hl j)⟩) h0 hx
    rw [Slots,B.refs.col.plane.projection a x w hy]
    exact B.refs.col.plane.right_letters a x w hw (fun j _ => ⟨c,B.live (hl j)⟩) hy
  obtain ⟨_,hy,_,_,_⟩ := B.refs.first.zeros x w
    (fun j _ => ⟨(c,a),B.refs.subset _ (hl j)⟩) h0 hx
  rw [← slots_flip,Slots,B.refs.col.plane.transpose.projection a x w hy]
  exact B.refs.col.plane.transpose.right_letters a x w hw (fun j _ => ⟨c,B.live (hl j)⟩) hy

theorem col_request [NeZero u] (hb : B.Limit N M)
    {c : ZMod p} {e : Fin B.count → V} (he : B.colAt c e) :
    B.Request (B.fee N M) (fun y => y.2.1) c e := by
  rcases he with ⟨a,x,w,hw,hl,rfl⟩|⟨a,x,w,hw,hl,rfl⟩
  · exact B.offer102 hb _ _ _ _ hw hl
  exact B.offer120 hb _ _ _ _ hw hl

#print axioms col_alphabet
#print axioms col_request
end Board
end Cyclic.Orders.Joint.Response
end
