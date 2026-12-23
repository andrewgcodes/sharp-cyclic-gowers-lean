import OrdersHistorical
import OrdersNominationJoint

/-! A common list kills both full reference sections. The
new lift is needed only on live labels. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open Cube (pr)
open Sharp (eps)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false

open NearFour (Vec Lifts Freiman Separate)

variable {p n : ℕ} {V : Type} [AddCommGroup V] [Module ℝ V]

def Kills (P : ZMod p → Prop) {r : ℕ} (Z : ZMod p → Vec r) (f : ZMod p → V) :=
  ∀ {J : Type} [Fintype J] (x : J → ZMod p) (w : J → ℤ),
    (∀ j, w j ≠ 0 → P (x j)) → (∑ j, w j = 0) → Menu.eval (Z ∘ x) w = 0 →
    Menu.eval (f ∘ x) w = 0

lemma kills_pair {P : ZMod p → Prop} {f g : ZMod p → V}
    (h : Readable n P (fun z => (f z,g z))) :
    ∃ r, ∃ Z : ZMod p → Vec r, Lifts n Z ∧ Kills P Z f ∧ Kills P Z g := by
  obtain ⟨r,Z,hZ,h⟩ := h.kill
  refine ⟨r,Z,hZ,?_,?_⟩
  · intro J _ x w hx hw he
    simpa only [Menu.eval,Function.comp_apply,Prod.fst_sum,Prod.smul_fst,Prod.fst_zero]
      using congrArg Prod.fst (h x w hx hw he)
  intro J _ x w hx hw he
  simpa only [Menu.eval,Function.comp_apply,Prod.snd_sum,Prod.smul_snd,Prod.snd_zero]
    using congrArg Prod.snd (h x w hx hw he)

#print axioms kills_pair
end Cyclic.Orders.Joint.Response
end
