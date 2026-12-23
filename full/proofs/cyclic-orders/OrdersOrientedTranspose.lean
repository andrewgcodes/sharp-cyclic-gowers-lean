import OrdersOrientedDefs

/-! Fix the order of a private plane before testing any shift.
The ordinary list in the moving position determines the
displacement in that orientation. -/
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

variable {p n m : ℕ} {V : Type} [AddCommGroup V] [Module ℝ V]

def LocalPlane.transpose {A : ZMod p × ZMod p → Prop}
    {q : ZMod p → ZMod p → V} (M : LocalPlane n m A q) :
    LocalPlane n m (A ∘ Prod.swap) (Function.swap q) :=
  ⟨M.s,M.r,M.d,M.plane.transpose,M.width⟩

abbrev Ten := Fin 10
abbrev Ends (p : ℕ) := Ten → ZMod p

variable {H : Type} [AddCommGroup H] {r : ℕ}

def Letter (b : ℕ) (Z : ZMod p → Vec r) (x : Ends p) (w : Ten → ℤ) :=
  cost w ≤ 2^b ∧ (∑ i, w i = 0) ∧ eval (Z ∘ x) w = 0

def Slots (x : Ends p) (w : Ten → ℤ) (q : ZMod p → H) := eval (q ∘ x) w

theorem slots_flip {s d : ℕ} {A : ZMod p × ZMod p → Prop}
    {q : ZMod p → ZMod p → V} (M : Menu.Plane p r s d n A q)
    (a : ZMod p) (x : Ends p) (w : Ten → ℤ) :
    Slots x w (M.transpose.hidden a) = Slots x w (fun z => M.hidden z a) := by
  unfold Slots
  exact Menu.eval_eq w (fun _ _ => M.transpose_hidden _ _)

#print axioms slots_flip
end Cyclic.Orders.Joint.Response
end
