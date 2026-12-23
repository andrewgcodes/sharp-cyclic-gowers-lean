import OrdersActivationCompare

/-! The same first reference is used for all letters in a
relation. Formal terms contribute zero, regardless of which
anchor coordinates are used to present their inputs. -/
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

open Cyclic.Orders.Joint.Drift (Space step real)
open Cyclic.Orders.Joint.Activation (fill take live)
open NearFour.Metric (Close)
namespace Return.Anchored
variable {p : ℕ} [Fact (Nat.Prime p)] {H m n l w g x j k A J K t b : ℕ}
    {D : Point (ZMod p) → Prop} {F : Point (ZMod p) → ℝ}
    {Z : Return H m n l w g x j D F} (Y : Z.Anchored k A J K t b)
    {I : Type} [Fintype I] {d : ℕ}

theorem first_reading (i : Fin 3) (a : I → Option (Y.LetterAt i))
    (u : I → ℤ) (hu : cost u ≤ 2^d) (hd : d ≤ g) (he : eval (Y.input i ∘ a) u = 0) :
    IBox H Z.chosen.U (eval (fun s => Y.slot i (a s) (Board.label i Y.a)) u) := by
  let c := Board.label i Y.a
  let f := fun e : Y.LetterAt i => e.value
  have hq : eval (f ∘ take a) (u ∘ Subtype.val) = 0 :=
    (Activation.filter_eval f a u).trans he
  have h₁ : d+Z.board.bits ≤ Z.rate := by
    have hl := Z.limit
    rw [Z.relations] at hl
    omega
  have h := Z.chosen.relation i c ⟨Y.a,Y.first,rfl⟩ (u ∘ Subtype.val) (f ∘ take a) h₁
    ((Activation.filter_cost a u).trans hu)
    (fun s _ => (take a s).second_label) hq
  let F' := Z.chosen.C i c ∘ f
  have hc : (fun s => Y.slot i (a s) c) = fill F' ∘ a := by
    funext s
    cases h : a s <;> simp [h,slot,input,fill,F',f,Z.chosen.zero]
  change IBox _ _ (eval (F' ∘ take a) (u ∘ Subtype.val)) at h
  rw [Activation.filter_eval] at h
  rw [hc]
  exact h

def charge (d g H : ℕ) := (2:ℝ)^H + 2^d*localError g H

theorem controlled (i : Fin 3) (a : I → Option (Y.LetterAt i)) (y : I → ZMod p)
    (u : I → ℤ) (hu : cost u ≤ 2^d) (hd : d ≤ g) (he : eval (Y.input i ∘ a) u = 0)
    (hy : ∀ s, Y.atPoint i (a s) (y s)) :
    Close (step Z.chosen.U Y.W) (charge d g H)
      (real Z.chosen.U Y.W (eval (fun s => Y.slot i (a s) (y s)) u) -
        eval (fun s => Y.clock i (a s) (y s-Board.label i Y.a)) u) := by
  have hr := Drift.box_close (Y.first_reading i a u hu hd he) Y.W
  have hc := Probe.close_eval _ u (fun s => Y.compare i (a s) (y s) (hy s))
  rw [Menu.eval_sub,Menu.eval_map,Menu.eval_sub,map_sub] at hc
  have h := hr.add hc
  rw [← add_sub_assoc,add_sub_cancel] at h
  exact h.mono (by
    unfold charge
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast hu)
      (by unfold localError; positivity)))

#print axioms first_reading
#print axioms controlled
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
