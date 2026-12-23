import OrdersSplit012
import OrdersDriftDigit

/-! Coordinate 0 is fixed. The two supports in coordinate 1
can vary independently with each word in coordinate 2. -/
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

abbrev Idx012 (a : ZMod p) :=
  Σ i : Fin B.count, Option (Fin (B.priv.first (a+(B.v i).1)).s)

def digits012 (a : ZMod p) (x : Ends p) (w : Ten → ℤ)
    (ij : B.Idx012 a) : ℤ :=
  let i := ij.1
  digit (B.priv.first (a+(B.v i).1)).plane.Y (B.v i).2.2 x w ij.2

lemma rank012 (a : ZMod p) :
    Fintype.card (B.Idx012 a) ≤ B.count*(B.n+1) :=
  digit_count _ (fun i => (B.priv.first (a+(B.v i).1)).plane.hy.size)

namespace Chosen
variable {B} (Q : Chosen B r l)

theorem coordinates012 (a b : ZMod p) (x : Ends p) (w : Ten → ℤ)
    (hw : Letter B.b B.refs.third.X x w) (hl : ∀ j, Q.D (a,b,x j)) (i : Fin B.count)
    (t : Option (Fin (B.priv.first (a+(B.v i).1)).s)) :
    (B.digits012 a x w ⟨i,t⟩).natAbs ≤ 2^(B.b+B.n) ∧
    eval (shifted (B.priv.first (a+(B.v i).1)).plane.Y (B.v i).2.2 ∘ x) w t = (B.digits012 a x w ⟨i,t⟩:ℝ) := by
  obtain ⟨hc,h0,hx⟩ := hw
  have ht := (B.refs.third.zeros x w
    (fun j _ => ⟨(a,b),B.refs.subset _ (Q.sub _ (hl j))⟩) h0 hx).1
  exact digit_spec (B.priv.first (a+(B.v i).1)).plane.hy _ _ _ hc h0 ht t

theorem removed012 (z : Point (ZMod p)) (hz : Q.D z) (b : ZMod p)
    (x : Ends p) (w : Ten → ℤ) (hw : Letter B.b B.refs.third.X x w)
    (hl : ∀ j, Q.D (z.1,b,x j)) (i : Fin B.count) :
    IBox B.bits (B.columns Q.σ z i)
      (B.sum012 z.1 b x w - Q.C 0 z.1 (Slots x w (B.refs.row.plane.hidden b)) -
        B.replica012 z.1 b x w i - Slots x w (B.refs.col.plane.hidden z.1) i) := by
  have hs (j) := Q.sub _ (hl j)
  have he : B.rowAt z.1 (Slots x w (B.refs.row.plane.hidden b)) :=
    Or.inl ⟨b,x,w,hw,hs,rfl⟩
  exact remove_one (B.identity012 z.1 b x w hw hs i)
    (Q.offered z hz 0 (Slots x w (B.refs.row.plane.hidden b)) he z (Q.sub _ hz) rfl i)

#print axioms removed012
#print axioms coordinates012
end Chosen
end Board
end Cyclic.Orders.Joint.Response
end
