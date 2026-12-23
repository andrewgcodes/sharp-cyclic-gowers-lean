import OrdersNearFourDefs

noncomputable section
namespace Cyclic.Orders.NearFour
open Finset
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false


inductive Batch {I : Type} [Fintype I] (p : Law I) :
    ∀ {Ω : Type} [Fintype Ω], Law Ω → (Ω → I → Prop) → ℕ → Prop where
  | one : Batch p p (fun i j => i=j) 1
  | pair {Ω : Type} [Fintype Ω] {μ : Law Ω} {R : Ω → I → Prop} {m : ℕ} :
      Batch p μ R m →
      Batch p (μ.prod μ) (fun z i => R z.1 i ∨ R z.2 i) (m+m)

#print axioms Batch

end Cyclic.Orders.NearFour
end
