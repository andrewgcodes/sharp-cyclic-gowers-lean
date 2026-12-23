import OrdersOrientedFreeze

/-! An arbitrary signed relation of measurements at one occupied
label gives an error in the common box. There is no common
support assumption for the different witnesses. -/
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
variable {p u h r l d : ℕ} [Fact (Nat.Prime p)] {V : Type} [AddCommGroup V]
  [Module ℝ V] {B : Board p V u h} (Q : Chosen B r l)

theorem relation (i : Fin 3) (c : ZMod p) (hc : ∃ z, Q.D z ∧ label i z = c)
    {J : Type} [Fintype J] (w : J → ℤ) (e : J → Fin B.count → V)
    (hd : d+B.bits ≤ r) (hw : cost w ≤ 2^d)
    (hs : ∀ j, w j ≠ 0 → B.eligible i c (e j)) (he : eval e w = 0) :
    IBox l Q.U (eval (Q.C i c ∘ e) w) := by
  obtain ⟨z,hz,rfl⟩ := hc
  exact Menu.relation (P:=B.columns Q.σ z) (n:=B.bits)
    (fun v hv => Q.common z hz v (fun j => (hv j).mono hd)) w e _ hw he
    (fun j t ht => Q.offered z hz i (e t) (hs t ht) z (Q.sub z hz) rfl j)

#print axioms relation
end Board.Chosen
end Cyclic.Orders.Joint.Response
end
