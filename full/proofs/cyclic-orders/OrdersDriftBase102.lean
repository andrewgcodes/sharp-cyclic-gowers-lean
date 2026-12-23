import OrdersSplit102
import OrdersDriftDigit

/-! Coordinate 1 is fixed. The two supports in coordinate 0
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

abbrev Idx102 (a : ZMod p) :=
  Σ i : Fin B.count, Option (Fin (B.priv.second (a+(B.v i).2.1)).transpose.s)

def digits102 (a : ZMod p) (x : Ends p) (w : Ten → ℤ)
    (ij : B.Idx102 a) : ℤ :=
  let i := ij.1
  digit (B.priv.second (a+(B.v i).2.1)).transpose.plane.Y (B.v i).2.2 x w ij.2

lemma rank102 (a : ZMod p) :
    Fintype.card (B.Idx102 a) ≤ B.count*(B.n+1) :=
  digit_count _ (fun i => (B.priv.second (a+(B.v i).2.1)).transpose.plane.hy.size)

namespace Chosen
variable {B} (Q : Chosen B r l)

theorem coordinates102 (a b : ZMod p) (x : Ends p) (w : Ten → ℤ)
    (hw : Letter B.b B.refs.third.X x w) (hl : ∀ j, Q.D (b,a,x j)) (i : Fin B.count)
    (t : Option (Fin (B.priv.second (a+(B.v i).2.1)).transpose.s)) :
    (B.digits102 a x w ⟨i,t⟩).natAbs ≤ 2^(B.b+B.n) ∧
    eval (shifted (B.priv.second (a+(B.v i).2.1)).transpose.plane.Y (B.v i).2.2 ∘ x) w t = (B.digits102 a x w ⟨i,t⟩:ℝ) := by
  obtain ⟨hc,h0,hx⟩ := hw
  have ht := (B.refs.third.zeros x w
    (fun j _ => ⟨(b,a),B.refs.subset _ (Q.sub _ (hl j))⟩) h0 hx).1
  exact digit_spec (B.priv.second (a+(B.v i).2.1)).transpose.plane.hy _ _ _ hc h0 ht t

theorem removed102 (z : Point (ZMod p)) (hz : Q.D z) (b : ZMod p)
    (x : Ends p) (w : Ten → ℤ) (hw : Letter B.b B.refs.third.X x w)
    (hl : ∀ j, Q.D (b,z.2.1,x j)) (i : Fin B.count) :
    IBox B.bits (B.columns Q.σ z i)
      (B.sum102 z.2.1 b x w - Q.C 1 z.2.1 (Slots x w (B.refs.col.plane.hidden b)) -
        B.replica102 z.2.1 b x w i - Slots x w (B.refs.row.plane.hidden z.2.1) i) := by
  have hs (j) := Q.sub _ (hl j)
  have he : B.colAt z.2.1 (Slots x w (B.refs.col.plane.hidden b)) :=
    Or.inl ⟨b,x,w,hw,hs,rfl⟩
  exact remove_one (B.identity102 z.2.1 b x w hw hs i)
    (Q.offered z hz 1 (Slots x w (B.refs.col.plane.hidden b)) he z (Q.sub _ hz) rfl i)

#print axioms removed102
#print axioms coordinates102
end Chosen
end Board
end Cyclic.Orders.Joint.Response
end
