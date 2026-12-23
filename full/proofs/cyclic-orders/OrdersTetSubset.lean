import OrdersTetFaces

/-! Quadruples restrict by support inclusion. Both
directions use the same four slots and error bound. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open Menu (eval cost)
open NearFour (Vec Lifts Freiman Separate)
open NearFour.Slope (alt4 Quad)
open scoped Classical BigOperators
set_option autoImplicit false
namespace Alternating
variable {p d m n : ℕ} {V : Type} [AddCommGroup V]
  {D : ZMod p → Prop} {u : Point (ZMod p)}


theorem weaken {T : ZMod p → Prop} (h : Quad D u) (ht : ∀ x, D x → T x) : Quad T u :=
  ⟨ht _ h.1,ht _ h.2.1,ht _ h.2.2.1,ht _ h.2.2.2⟩

#print axioms weaken
end Alternating
end Cyclic.Orders.Joint.Response
end
