import OrdersSplit201
import OrdersDriftDigit

/-! Coordinate 2 is fixed. The two supports in coordinate 0
can vary independently with each word in coordinate 1. -/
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

abbrev Idx201 (a : ZMod p) :=
  Σ i : Fin B.count, Option (Fin (B.priv.third (a+(B.v i).2.2)).s)

def digits201 (a : ZMod p) (x : Ends p) (w : Ten → ℤ)
    (ij : B.Idx201 a) : ℤ :=
  let i := ij.1
  digit (B.priv.third (a+(B.v i).2.2)).plane.Y (B.v i).2.1 x w ij.2

lemma rank201 (a : ZMod p) :
    Fintype.card (B.Idx201 a) ≤ B.count*(B.n+1) :=
  digit_count _ (fun i => (B.priv.third (a+(B.v i).2.2)).plane.hy.size)

namespace Chosen
variable {B} (Q : Chosen B r l)

theorem coordinates201 (a b : ZMod p) (x : Ends p) (w : Ten → ℤ)
    (hw : Letter B.b B.refs.second.X x w) (hl : ∀ j, Q.D (b,x j,a)) (i : Fin B.count)
    (t : Option (Fin (B.priv.third (a+(B.v i).2.2)).s)) :
    (B.digits201 a x w ⟨i,t⟩).natAbs ≤ 2^(B.b+B.n) ∧
    eval (shifted (B.priv.third (a+(B.v i).2.2)).plane.Y (B.v i).2.1 ∘ x) w t = (B.digits201 a x w ⟨i,t⟩:ℝ) := by
  obtain ⟨hc,h0,hx⟩ := hw
  have ht := (B.refs.second.zeros x w
    (fun j _ => ⟨(a,b),B.refs.subset _ (Q.sub _ (hl j))⟩) h0 hx).1
  exact digit_spec (B.priv.third (a+(B.v i).2.2)).plane.hy _ _ _ hc h0 ht t

theorem removed201 (z : Point (ZMod p)) (hz : Q.D z) (b : ZMod p)
    (x : Ends p) (w : Ten → ℤ) (hw : Letter B.b B.refs.second.X x w)
    (hl : ∀ j, Q.D (b,x j,z.2.2)) (i : Fin B.count) :
    IBox B.bits (B.columns Q.σ z i)
      (B.sum201 z.2.2 b x w - Q.C 2 z.2.2 (Slots x w (B.refs.last.plane.hidden b)) -
        B.replica201 z.2.2 b x w i - Slots x w (fun y => B.refs.row.plane.hidden y z.2.2) i) := by
  have hs (j) := Q.sub _ (hl j)
  have he : B.lastAt z.2.2 (Slots x w (B.refs.last.plane.hidden b)) :=
    Or.inl ⟨b,x,w,hw,hs,rfl⟩
  exact remove_one (B.identity201 z.2.2 b x w hw hs i)
    (Q.offered z hz 2 (Slots x w (B.refs.last.plane.hidden b)) he z (Q.sub _ hz) rfl i)

#print axioms removed201
#print axioms coordinates201
end Chosen
end Board
end Cyclic.Orders.Joint.Response
end
