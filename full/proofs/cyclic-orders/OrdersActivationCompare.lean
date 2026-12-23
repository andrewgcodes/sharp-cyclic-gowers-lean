import OrdersActivationMixed

/-! Compare a letter on a third occupied label with the first
reference. The reference measurement uses the same response
function as the original label. -/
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

open Cyclic.Orders.Joint.Drift (Space real step)
open NearFour.Metric (Close)
open Cyclic.Orders.Joint.Pilot (Star Measure)
namespace Board.Chosen.Clocks
variable {p u h r l k : ℕ} [Fact (Nat.Prime p)] {B : Board p ℝ u h}
  {Q : Chosen B r l} {W : Submodule ℝ (Vec Q.d)} {X : Q.Clocks W k}
  {A J K t b : ℕ} {E : Point (ZMod p) → Prop}
namespace Active
variable {Y : X.Both A J K t b E} {i : Fin 3} {c c' : ZMod p}
    (e : Active Y i c c')

def SupportedAt (y : ZMod p) :=
  Star (Q.D ∘ (X.tasks e.order).order) e.a e.j y

theorem compare (hE : ∀ z, E z → Q.D z) {y : ZMod p} (hy : e.SupportedAt y) :
    Close (step Q.U W) (2^(B.length+(l+1)+1+1))
      (real Q.U W (Q.C i y e.value-Q.C i c' e.value)-e.clock (y-c')) := by
  have hs : eps k ≤ pr (Star (Q.D ∘ (X.tasks e.order).order) e.a e.j) :=
    e.recurrent.trans (Cube.pr_mono fun _ h j => hE _ (h j))
  have h := ((X.tasks e.order).clocks e.a).fit e.j e.valid hs y c' hy e.second
  rw [evaluates,evaluates,e.slot] at h
  exact h

end Active
end Board.Chosen.Clocks

open Cyclic.Orders.Joint.Activation (fill take live)
namespace Return.Anchored
variable {p : ℕ} [Fact (Nat.Prime p)] {H m n l w g x j k A J K t b : ℕ}
    {D : Point (ZMod p) → Prop} {F : Point (ZMod p) → ℝ}
    {Z : Return H m n l w g x j D F} (Y : Z.Anchored k A J K t b)

def input (i : Fin 3) := fill (fun e : Y.LetterAt i => e.value)

def clock (i : Fin 3) := fill (fun e : Y.LetterAt i => e.clock)

def slot (i : Fin 3) (a : Option (Y.LetterAt i)) (y : ZMod p) :=
  Z.chosen.C i y (Y.input i a)

def atPoint (i : Fin 3) (a : Option (Y.LetterAt i)) (y : ZMod p) :=
  ∀ e, a = some e → e.SupportedAt y

theorem compare (i : Fin 3) (a : Option (Y.LetterAt i)) (y : ZMod p)
    (hy : Y.atPoint i a y) :
    let c := Board.label i Y.a
    Close (step Z.chosen.U Y.W) (localError g H)
      (real Z.chosen.U Y.W (Y.slot i a y - Y.slot i a c)-Y.clock i a (y-c)) := by
  cases a with
  | none =>
    simp only [slot,input,fill,Option.elim_none,clock,Z.chosen.zero,sub_zero,map_zero,
      AddMonoidHom.zero_apply]
    exact ⟨0,by rw [norm_zero];unfold localError; positivity,map_zero _⟩
  | some e =>
    have h := e.compare Y.sub (hy e rfl)
    rw [Z.relations] at h
    exact h

#print axioms compare
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
