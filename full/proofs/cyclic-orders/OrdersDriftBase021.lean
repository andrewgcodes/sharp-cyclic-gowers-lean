import OrdersSplit021
import OrdersDriftDigit

/-! Coordinate 0 is fixed. The two supports in coordinate 2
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

abbrev Idx021 (a : ZMod p) :=
  Σ i : Fin B.count, Option (Fin (B.priv.first (a+(B.v i).1)).transpose.s)

def digits021 (a : ZMod p) (x : Ends p) (w : Ten → ℤ)
    (ij : B.Idx021 a) : ℤ :=
  let i := ij.1
  digit (B.priv.first (a+(B.v i).1)).transpose.plane.Y (B.v i).2.1 x w ij.2

lemma rank021 (a : ZMod p) :
    Fintype.card (B.Idx021 a) ≤ B.count*(B.n+1) :=
  digit_count _ (fun i => (B.priv.first (a+(B.v i).1)).transpose.plane.hy.size)

namespace Chosen
variable {B} (Q : Chosen B r l)

theorem coordinates021 (a b : ZMod p) (x : Ends p) (w : Ten → ℤ)
    (hw : Letter B.b B.refs.second.X x w) (hl : ∀ j, Q.D (a,x j,b)) (i : Fin B.count)
    (t : Option (Fin (B.priv.first (a+(B.v i).1)).transpose.s)) :
    (B.digits021 a x w ⟨i,t⟩).natAbs ≤ 2^(B.b+B.n) ∧
    eval (shifted (B.priv.first (a+(B.v i).1)).transpose.plane.Y (B.v i).2.1 ∘ x) w t = (B.digits021 a x w ⟨i,t⟩:ℝ) := by
  obtain ⟨hc,h0,hx⟩ := hw
  have ht := (B.refs.second.zeros x w
    (fun j _ => ⟨(b,a),B.refs.subset _ (Q.sub _ (hl j))⟩) h0 hx).1
  exact digit_spec (B.priv.first (a+(B.v i).1)).transpose.plane.hy _ _ _ hc h0 ht t

theorem removed021 (z : Point (ZMod p)) (hz : Q.D z) (b : ZMod p)
    (x : Ends p) (w : Ten → ℤ) (hw : Letter B.b B.refs.second.X x w)
    (hl : ∀ j, Q.D (z.1,x j,b)) (i : Fin B.count) :
    IBox B.bits (B.columns Q.σ z i)
      (B.sum021 z.1 b x w - Q.C 0 z.1 (Slots x w (fun y => B.refs.row.plane.hidden y b)) -
        B.replica021 z.1 b x w i - Slots x w (B.refs.last.plane.hidden z.1) i) := by
  have hs (j) := Q.sub _ (hl j)
  have he : B.rowAt z.1 (Slots x w (fun y => B.refs.row.plane.hidden y b)) :=
    Or.inr ⟨b,x,w,hw,hs,rfl⟩
  exact remove_one (B.identity021 z.1 b x w hw hs i)
    (Q.offered z hz 0 (Slots x w (fun y => B.refs.row.plane.hidden y b)) he z (Q.sub _ hz) rfl i)

#print axioms removed021
#print axioms coordinates021
end Chosen
end Board
end Cyclic.Orders.Joint.Response
end
