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
theorem offer102 (hb : B.Limit N M)
    (c a : ZMod p) (x : Ends p) (w : Ten → ℤ)
    (hw : Letter B.b B.refs.third.X x w)
    (hl : ∀ j, B.refs.live (a,c,x j)) :
    B.Request (B.fee N M) (fun y => y.2.1) c (Slots x w (B.refs.col.plane.hidden a)) := by
  obtain ⟨hw,hzero,hx⟩ := hw
  have hcross (j) := B.refs.cross (a,c,x j) (B.refs.subset _ (hl j))
  obtain ⟨ht,_,hy,_,href⟩ := B.refs.third.zeros x w
    (fun j _ => ⟨(a,c),B.refs.subset _ (hl j)⟩) hzero hx
  apply B.request_of hb B.refs.col.plane.hz.size B.refs.col.width
    B.refs.last.plane.hz.size B.refs.last.width (j:=10) le_rfl
  let S := fun j z => B.E (z,c,x j)
  have hS (j) : eps (B.n+3) ≤ pr (S j) := (hcross j).1.1.1.2.1
  let H := fun i => (B.priv.second (c+(B.v i).2.1)).transpose
  refine Menu.offer (t:=B.t) (bits:=B.bits) hS B.size a B.refs.a
    B.refs.col.plane B.refs.last.plane x c w 0 hw hzero
    (fun j _ => ⟨(hcross j).1.1.1.1,(hcross j).1.1.2.1⟩)
    (fun _ _ _ hz => ⟨c,hz⟩) (fun j _ _ hz => ⟨x j,hz⟩) hy href ht
    B.refs.live (fun y => y.2.1) B.columns _ _ H
    (fun i => (B.v i).1) (fun i => (B.v i).2.2)
    (fun j z => B.F (z,c,x j)) (fun j => B.R c (x j)) ?_ ?_ ?_
  · intro j z hz i
    change B.F (z,c,x j) - B.F ((z,c,x j) + B.v i) =
      B.S z (x j) i + B.T z c i + B.R c (x j) i
    rw [B.identity _ hz i]
    abel
  · intro i j z hz
    exact B.shift _ hz i
  intro σ y _ he i
  have h' : (B.priv.second (y.2.1+(B.v i).2.1)).transpose.plane.Serves B.b (B.n+3+2)
      B.t σ (B.columns σ y i) B.bits := (B.valid σ (y+B.v i)).second.2.serve
  change y.2.1 = c at he
  rw [he] at h'
  exact @h'

#print axioms offer102
end Board
end Cyclic.Orders.Joint.Response
end
