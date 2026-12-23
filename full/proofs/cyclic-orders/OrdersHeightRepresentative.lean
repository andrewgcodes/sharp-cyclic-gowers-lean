import OrdersArbitrarySheet
import OrdersResponseSource
import OrdersAritySelected

/-! Use the real line identities on the standard frequency
representatives. Clearing their common denominator gives
literal equalities in frequency units. -/
noncomputable section
namespace Cyclic.Orders.Joint.Height
open Finset Gowers
open Gowers.Glue (unit X)
open NearFour (Freiman)
open Response (Point Separate3 toSteps Sheet)
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p n A L b t : ℕ}


lemma clear_line {H : Type} [AddCommGroup H] {D : H → Prop} {u : H → ℝ}
    {c : ℝ} (hc : c ≠ 0) (h : Freiman D (fun x => u x / c)) :
    Freiman D u := by
  intro a b x y ha hb hx hy he
  have ht := h a b x y ha hb hx hy he
  change u a / c + u b / c = u x / c + u y / c at ht
  rw [← add_div,← add_div] at ht
  exact (div_left_inj' hc).mp ht

theorem clear_triple {H : Type} [AddCommGroup H] {D : Point H → Prop}
    {F : Point H → ℝ} {c : ℝ} (hc : c ≠ 0) (h : Separate3 D (fun z => F z / c)) :
    Separate3 D F :=
  ⟨fun y z => clear_line hc (h.first y z),fun x z => clear_line hc (h.second x z),
    fun x y => clear_line hc (h.third x y)⟩

def representative (ξ : X p 3 → ZMod p) (z : Point (ZMod p)) : ℝ :=
  (ξ (toSteps p z)).val

theorem frequency_source [NeZero p] {E : X p 3 → Prop} {ξ : X p 3 → ZMod p}
    {f : ZMod p → ℝ} (h : Arity.Selected 2 n f E ξ) :
    eps n ≤ Cube.pr (E ∘ toSteps p) ∧ Separate3 (E ∘ toSteps p) (representative ξ) := by
  obtain ⟨hE,hz⟩ := Response.source (Arity.selected_two.mp h)
  exact ⟨hE,clear_triple (Nat.cast_ne_zero.mpr (NeZero.ne p) : (p:ℝ) ≠ 0) hz⟩

#print axioms clear_line
#print axioms clear_triple
#print axioms frequency_source

end Cyclic.Orders.Joint.Height
end
