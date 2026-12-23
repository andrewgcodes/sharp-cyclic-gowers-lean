import OrdersPrivateBox

/-! A shifted plane uses exactly the original character list.
In particular no new choice of seed or box is needed for a
different shift. -/
noncomputable section
namespace Cyclic.Orders.Joint.Menu
open Finset
open Cube (pr)
open Sharp (eps)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false

open Denom.Exact (IBox)
open Cyclic.Orders.Joint.Dilation (Seed mult Covers)
open NearFour (Vec Lifts)
variable {I : Type} {n r p : ℕ} [NeZero p]

lemma RegularLift.translate {Z : ZMod p → I → ℝ} {α : I → ZMod p}
    (hz : RegularLift Z α) (u : ZMod p) :
    RegularLift (fun x => Z (x+u)) α := by
  obtain ⟨β,hβ⟩ := hz
  refine ⟨fun i => β i + ZMod.toAddCircle (α i*u),?_⟩
  intro x i
  rw [hβ,mul_add,map_add,add_assoc,add_comm (ZMod.toAddCircle (α i*x))]

def shifted (Z : ZMod p → Vec r) (u : ZMod p) := fun x => aug (Z (x+u))

lemma shifted_lift {Z : ZMod p → Vec r} (hz : Lifts n Z) :
    ∃ α, ∀ u, RegularLift (shifted Z u) α := by
  obtain ⟨α,hα⟩ := aug_lift hz 0
  simp only [add_zero] at hα
  exact ⟨α,hα.translate⟩

omit [NeZero p] in
lemma shifted_bound {Z : ZMod p → Vec r} (hz : Lifts n Z) (u x : ZMod p) :
    Bounded n (shifted Z u x) := aug_le (hz.bound _)

lemma shifted_digits {Z : ZMod p → Vec r} (hz : Lifts n Z) (u : ZMod p)
    {J : Type} [Fintype J] (x : J → ZMod p) (w : J → ℤ)
    (hw : ∑ j, w j = 0) (h : eval x w = 0) :
    Integral (eval (shifted Z u ∘ x) w) := by
  obtain ⟨α,hα⟩ := shifted_lift hz
  have e := (hα u).word w hw x
  rw [h] at e
  exact e.zero

#print axioms shifted_lift
#print axioms shifted_digits
end Cyclic.Orders.Joint.Menu
end
