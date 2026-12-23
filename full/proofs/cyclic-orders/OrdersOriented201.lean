import OrdersOrientedTranspose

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
variable {p u h N M : ℕ} [Fact (Nat.Prime p)] [NeZero u] {V : Type}
  [AddCommGroup V] [Module ℝ V] (B : Board p V u h)

set_option maxHeartbeats 1600000 in
theorem offer201 (hb : B.Limit N M)
    (c a : ZMod p) (x : Ends p) (w : Ten → ℤ)
    (hw : Letter B.b B.refs.second.X x w)
    (hl : ∀ j, B.refs.live (a,x j,c)) :
    B.Request (B.fee N M) (fun y => y.2.2) c (Slots x w (B.refs.last.plane.hidden a)) := by
  obtain ⟨hw,hzero,hx⟩ := hw
  have hcross (j) := B.refs.cross (a,x j,c) (B.refs.subset _ (hl j))
  obtain ⟨ht,_,hy,_,href⟩ := B.refs.second.zeros x w
    (fun j _ => ⟨(c,a),B.refs.subset _ (hl j)⟩) hzero hx
  apply B.request_of hb B.refs.last.plane.hz.size B.refs.last.width
    B.refs.col.plane.hz.size B.refs.col.width (j:=10) le_rfl
  let S := fun j z => B.E (z,x j,c)
  have hS (j) : eps (B.n+3) ≤ pr (S j) := (hcross j).1.1.1.2.1
  let H := fun i => (B.priv.third (c+(B.v i).2.2))
  refine Menu.offer (t:=B.t) (bits:=B.bits) hS B.size a B.refs.a
    B.refs.last.plane B.refs.col.plane x c w 0 hw hzero
    (fun j _ => ⟨(hcross j).1.1.1.1,(hcross j).1.1.2.1⟩)
    (fun _ _ _ hz => ⟨c,hz⟩) (fun j _ _ hz => ⟨x j,hz⟩) hy href ht
    B.refs.live (fun y => y.2.2) B.columns _ _ H
    (fun i => (B.v i).1) (fun i => (B.v i).2.1)
    (fun j z => B.F (z,x j,c)) (fun j => B.R (x j) c) ?_ ?_ ?_
  · intro j z hz i
    change B.F (z,x j,c) - B.F ((z,x j,c) + B.v i) =
      B.T z (x j) i + B.S z c i + B.R (x j) c i
    rw [B.identity _ hz i]
    abel
  · intro i j z hz
    exact B.shift _ hz i
  intro σ y _ he i
  have h' : (B.priv.third (y.2.2+(B.v i).2.2)).plane.Serves B.b (B.n+3+2)
      B.t σ (B.columns σ y i) B.bits := (B.valid σ (y+B.v i)).third.1.serve
  change y.2.2 = c at he
  rw [he] at h'
  exact @h'

#print axioms offer201
end Board
end Cyclic.Orders.Joint.Response
end
