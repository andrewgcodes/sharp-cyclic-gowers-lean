import OrdersQuotDefs

noncomputable section
namespace Cyclic.Orders.Nil
open Finset MeasureTheory Filter Topology
open scoped Classical BigOperators ComplexConjugate InnerProductSpace ENNReal
set_option autoImplicit false

variable {Y L : Type} [TopologicalSpace Y] [MeasurableSpace Y] [Group L] [TopologicalSpace L]
variable {μ : Measure Y} {ρ : Measure (Y × Y)} {R : L → Y → Y}

/-- Both faces have law μ. Their joint law is separately invariant
under the displacement group, and the faces lie in a common orbit. -/
structure FaceLaw (μ : Measure Y) (ρ : Measure (Y × Y)) (R : L → Y → Y) : Prop where
  cont : Continuous (Function.uncurry R)
  mul : ∀ l k y, R (l*k) y = R l (R k y)
  fst : MeasurePreserving Prod.fst ρ μ
  snd : MeasurePreserving Prod.snd ρ μ
  left : ∀ l, MeasurePreserving (fun p => (R l p.1,p.2)) ρ ρ
  right : ∀ l, MeasurePreserving (fun p => (p.1,R l p.2)) ρ ρ
  orbit : ∀ᵐ p ∂ρ, ∃ l, R l p.1 = p.2

end Cyclic.Orders.Nil
end
