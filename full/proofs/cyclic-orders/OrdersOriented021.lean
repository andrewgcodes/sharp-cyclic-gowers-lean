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
theorem offer021 (hb : B.Limit N M)
    (c a : ZMod p) (x : Ends p) (w : Ten → ℤ)
    (hw : Letter B.b B.refs.second.X x w)
    (hl : ∀ j, B.refs.live (c,x j,a)) :
    B.Request (B.fee N M) (fun y => y.1) c (Slots x w (fun z => B.refs.row.plane.hidden z a)) := by
  obtain ⟨hw,hzero,hx⟩ := hw
  have hcross (j) := B.refs.cross (c,x j,a) (B.refs.subset _ (hl j))
  obtain ⟨ht,hy,_,href,_⟩ := B.refs.second.zeros x w
    (fun j _ => ⟨(a,c),B.refs.subset _ (hl j)⟩) hzero hx
  rw [← slots_flip]
  apply B.request_of hb B.refs.row.plane.transpose.hz.size B.refs.row.width
    B.refs.col.plane.transpose.hz.size B.refs.col.width (j:=10) le_rfl
  let S := fun j z => B.E (c,x j,z)
  have hS (j) : eps (B.n+3) ≤ pr (S j) := (hcross j).1.1.1.2.2.2
  let H := fun i => (B.priv.first (c+(B.v i).1)).transpose
  refine Menu.offer (t:=B.t) (bits:=B.bits) hS B.size a B.refs.c
    B.refs.row.plane.transpose B.refs.col.plane.transpose x c w 0 hw hzero
    (fun j _ => ⟨(hcross j).1.1.1.1,(hcross j).2.1.1.1⟩)
    (fun _ _ _ hz => ⟨c,hz⟩) (fun j _ _ hz => ⟨x j,hz⟩) hy href ht
    B.refs.live (fun y => y.1) B.columns _ _ H
    (fun i => (B.v i).2.2) (fun i => (B.v i).2.1)
    (fun j z => B.F (c,x j,z)) (fun j => B.T c (x j)) ?_ ?_ ?_
  · intro j z hz i
    change B.F (c,x j,z) - B.F ((c,x j,z) + B.v i) =
      B.R (x j) z i + B.S c z i + B.T c (x j) i
    rw [B.identity _ hz i]
    abel
  · intro i j z hz
    exact B.shift _ hz i
  intro σ y _ he i
  have h' : (B.priv.first (y.1+(B.v i).1)).transpose.plane.Serves B.b (B.n+3+2)
      B.t σ (B.columns σ y i) B.bits := (B.valid σ (y+B.v i)).first.2.serve
  change y.1 = c at he
  rw [he] at h'
  exact @h'

#print axioms offer021
end Board
end Cyclic.Orders.Joint.Response
end
