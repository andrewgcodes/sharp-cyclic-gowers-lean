import OrdersDriftBase012

/-! The drift identity at a fixed occupied label in coordinate
0, with arbitrary independent supports in coordinate 1. -/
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

namespace Board.Chosen
variable {p u h r l : ℕ} [Fact (Nat.Prime p)] {V : Type}
  [AddCommGroup V] [Module ℝ V] {B : Board p V u h} (Q : Chosen B r l)

set_option maxHeartbeats 1400000 in
theorem drift012 (z : Point (ZMod p)) (hz : Q.D z) (hr : B.length+(B.bits+1)+1 ≤ r)
    {J : Type} [Fintype J] (b b' : J → ZMod p) (x : J → Ends p)
    (w : J → Ten → ℤ) (v : J → ℤ) (hv : cost v ≤ 2^B.length)
    (hw : ∀ j, Letter B.b B.refs.third.X (x j) (w j))
    (hl : ∀ j t, Q.D (z.1,b j,x j t)) (hl' : ∀ j t, Q.D (z.1,b' j,x j t))
    (he : ∀ k, eval (fun j => (b j-b' j)*(B.digits012 z.1 (x j) (w j) k : ZMod p)) v = 0) :
    IBox (B.length+(l+1)+1) Q.U (eval (fun j => Q.C 1 (b j) (Slots (x j) (w j) (B.refs.col.plane.hidden z.1)) -
      Q.C 1 (b' j) (Slots (x j) (w j) (B.refs.col.plane.hidden z.1))) v) := by
  let e := fun j => Slots (x j) (w j) (B.refs.col.plane.hidden z.1)
  let Y := fun (b : ZMod p) j => Q.C 1 b (e j)
  let X := fun (b : ZMod p) j => B.sum012 z.1 b (x j) (w j) - Q.C 0 z.1 (Slots (x j) (w j) (B.refs.row.plane.hidden b))
  let G := fun (b : ZMod p) j => B.replica012 z.1 b (x j) (w j)
  have hs (j : J) (b : ZMod p) (hh : ∀ t, Q.D (z.1,b,x j t)) :
      IBox l Q.U (X b j - Y b j) :=
    Q.split012 (by omega) _ _ _ _ (hw j) hh
  refine Menu.drift (P:=B.columns Q.σ z) (n:=B.bits)
    (fun y hy => Q.common z hz y (fun i => (hy i).mono hr)) v
    (fun j => Y (b j) j) (fun j => Y (b' j) j) (fun j => X (b j) j)
    (fun j => X (b' j) j) e (fun j => G (b j) j) (fun j => G (b' j) j) hv
    (fun j _ => hs j (b j) (hl j)) (fun j _ => hs j (b' j) (hl' j))
    (fun i j _ => Q.removed012 z hz (b j) _ _ (hw j) (hl j) i)
    (fun i j _ => Q.removed012 z hz (b' j) _ _ (hw j) (hl' j) i) ?_
  intro i
  exact (B.valid Q.σ (z+B.v i)).first.1.field v w b b' x
    (fun j t => B.digits012 z.1 (x j) (w j) ⟨i,t⟩)
    (B.v i).2.1 (B.v i).2.2 hv (fun j => (hw j).1)
    (fun j _ t _ => ⟨B.shift _ (B.live (Q.sub _ (hl j t))) i,
      B.shift _ (B.live (Q.sub _ (hl' j t))) i⟩)
    (fun j t => (Q.coordinates012 _ _ _ _ (hw j) (hl j) i t).2) (fun t => he ⟨i,t⟩)

#print axioms drift012
end Board.Chosen
end Cyclic.Orders.Joint.Response
end
