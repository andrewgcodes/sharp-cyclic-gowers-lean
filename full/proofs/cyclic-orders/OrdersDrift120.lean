import OrdersDriftBase120

/-! The drift identity at a fixed occupied label in coordinate
1, with arbitrary independent supports in coordinate 2. -/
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
theorem drift120 (z : Point (ZMod p)) (hz : Q.D z) (hr : B.length+(B.bits+1)+1 ≤ r)
    {J : Type} [Fintype J] (b b' : J → ZMod p) (x : J → Ends p)
    (w : J → Ten → ℤ) (v : J → ℤ) (hv : cost v ≤ 2^B.length)
    (hw : ∀ j, Letter B.b B.refs.first.X (x j) (w j))
    (hl : ∀ j t, Q.D (x j t,z.2.1,b j)) (hl' : ∀ j t, Q.D (x j t,z.2.1,b' j))
    (he : ∀ k, eval (fun j => (b j-b' j)*(B.digits120 z.2.1 (x j) (w j) k : ZMod p)) v = 0) :
    IBox (B.length+(l+1)+1) Q.U (eval (fun j => Q.C 2 (b j) (Slots (x j) (w j) (fun y => B.refs.last.plane.hidden y z.2.1)) -
      Q.C 2 (b' j) (Slots (x j) (w j) (fun y => B.refs.last.plane.hidden y z.2.1))) v) := by
  let e := fun j => Slots (x j) (w j) (fun y => B.refs.last.plane.hidden y z.2.1)
  let Y := fun (b : ZMod p) j => Q.C 2 b (e j)
  let X := fun (b : ZMod p) j => B.sum120 z.2.1 b (x j) (w j) - Q.C 1 z.2.1 (Slots (x j) (w j) (fun y => B.refs.col.plane.hidden y b))
  let G := fun (b : ZMod p) j => B.replica120 z.2.1 b (x j) (w j)
  have hs (j : J) (b : ZMod p) (hh : ∀ t, Q.D (x j t,z.2.1,b)) :
      IBox l Q.U (X b j - Y b j) :=
    Q.split120 (by omega) _ _ _ _ (hw j) hh
  refine Menu.drift (P:=B.columns Q.σ z) (n:=B.bits)
    (fun y hy => Q.common z hz y (fun i => (hy i).mono hr)) v
    (fun j => Y (b j) j) (fun j => Y (b' j) j) (fun j => X (b j) j)
    (fun j => X (b' j) j) e (fun j => G (b j) j) (fun j => G (b' j) j) hv
    (fun j _ => hs j (b j) (hl j)) (fun j _ => hs j (b' j) (hl' j))
    (fun i j _ => Q.removed120 z hz (b j) _ _ (hw j) (hl j) i)
    (fun i j _ => Q.removed120 z hz (b' j) _ _ (hw j) (hl' j) i) ?_
  intro i
  exact (B.valid Q.σ (z+B.v i)).second.1.field v w b b' x
    (fun j t => B.digits120 z.2.1 (x j) (w j) ⟨i,t⟩)
    (B.v i).2.2 (B.v i).1 hv (fun j => (hw j).1)
    (fun j _ t _ => ⟨B.shift _ (B.live (Q.sub _ (hl j t))) i,
      B.shift _ (B.live (Q.sub _ (hl' j t))) i⟩)
    (fun j t => (Q.coordinates120 _ _ _ _ (hw j) (hl j) i t).2) (fun t => he ⟨i,t⟩)

#print axioms drift120
end Board.Chosen
end Cyclic.Orders.Joint.Response
end
