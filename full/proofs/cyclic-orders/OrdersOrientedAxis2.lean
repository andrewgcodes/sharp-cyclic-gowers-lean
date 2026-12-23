import OrdersOriented201
import OrdersOriented210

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

def lastAt (c : ZMod p) (e : Fin B.count → V) :=
  (∃ (a : ZMod p) (x : Ends p) (w : Ten → ℤ), Letter B.b B.refs.second.X x w ∧
    (∀ j, B.refs.live (a,x j,c)) ∧ e = Slots x w (B.refs.last.plane.hidden a)) ∨
  (∃ (a : ZMod p) (x : Ends p) (w : Ten → ℤ), Letter B.b B.refs.first.X x w ∧
    (∀ j, B.refs.live (x j,a,c)) ∧ e = Slots x w (fun z => B.refs.last.plane.hidden z a))

theorem last_alphabet {c : ZMod p} {e : Fin B.count → V} (he : B.lastAt c e) :
    e ∈ Menu.alphabet (B.b+2*B.n) B.refs.last.plane.U := by
  rcases he with ⟨a,x,w,⟨hw,h0,hx⟩,hl,rfl⟩|⟨a,x,w,⟨hw,h0,hx⟩,hl,rfl⟩
  · obtain ⟨_,_,hy,_,_⟩ := B.refs.second.zeros x w
      (fun j _ => ⟨(c,a),B.refs.subset _ (hl j)⟩) h0 hx
    rw [Slots,B.refs.last.plane.projection a x w hy]
    exact B.refs.last.plane.right_letters a x w hw (fun j _ => ⟨c,B.live (hl j)⟩) hy
  obtain ⟨_,_,hy,_,_⟩ := B.refs.first.zeros x w
    (fun j _ => ⟨(a,c),B.refs.subset _ (hl j)⟩) h0 hx
  rw [← slots_flip,Slots,B.refs.last.plane.transpose.projection a x w hy]
  exact B.refs.last.plane.transpose.right_letters a x w hw (fun j _ => ⟨c,B.live (hl j)⟩) hy

theorem last_request [NeZero u] (hb : B.Limit N M)
    {c : ZMod p} {e : Fin B.count → V} (he : B.lastAt c e) :
    B.Request (B.fee N M) (fun y => y.2.2) c e := by
  rcases he with ⟨a,x,w,hw,hl,rfl⟩|⟨a,x,w,hw,hl,rfl⟩
  · exact B.offer201 hb _ _ _ _ hw hl
  exact B.offer210 hb _ _ _ _ hw hl

#print axioms last_alphabet
#print axioms last_request
end Board
end Cyclic.Orders.Joint.Response
end
