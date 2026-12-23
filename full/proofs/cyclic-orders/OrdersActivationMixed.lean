import OrdersActivationReturn
import OrdersActivationTicks

/-! The two row tests for one role, including formal letters
with an arbitrary clock entry. Only the bounded relation of an
individual letter to the generator list has a cost restriction. -/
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

open Cyclic.Orders.Joint.Drift (Space)
open Cyclic.Orders.Joint.Activation (fill ListData)
open Denom.Exact (ev)

namespace Return.Anchored
variable {p : ℕ} [Fact (Nat.Prime p)] {H m n l w g x j k A J K t b : ℕ}
    {D : Point (ZMod p) → Prop} {F : Point (ZMod p) → ℝ}
    {Z : Return H m n l w g x j D F} (Y : Z.Anchored k A J K t b)

set_option maxHeartbeats 800000 in
theorem mixed {I : Type} [Fintype I] (i : Fin 3)
    {d : ℕ} (L : ListData (fun e : Y.LetterAt i => e.value) H d)
    (a : I → Option (Y.LetterAt i)) (z : I → Fin L.d → ℤ)
    (c : ℕ) (hc : 1 ≤ c) (hp : c < p)
    (hcost : ∀ y, 2^H*cost (z y)+c ≤ 2^(A*t^b))
    (he : ∀ y, c • fill (fun e : Y.LetterAt i => e.value) (a y) = ev L.U (z y))
    (u v : I → ℤ) (y : I → ZMod p)
    (hv : ∀ j, a j ≠ none → (v j:ZMod p) = y j - Board.label i Y.a)
    (h0 : eval z u = 0) (h1 : eval z (fun j => u j*v j) = 0) :
    eval (fill (fun e : Y.LetterAt i => e.value) ∘ a) u = 0 ∧
    eval (fun j => fill (fun e : Y.LetterAt i => e.clock) (a j) (y j-Board.label i Y.a)) u ∈
      Y.group i := by
  obtain ⟨h,H'⟩ := L.mixed (Y.respects_value i) a z c hc hcost he u _ h0 h1
  refine ⟨h,?_⟩
  rw [← Activation.tick _ a u v y _ hv]
  exact Activation.cancel _ hc hp H'

#print axioms mixed
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
