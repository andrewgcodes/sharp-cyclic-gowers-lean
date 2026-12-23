import OrdersQuotDefs
import OrdersNetworkHaarGroup

noncomputable section
namespace Cyclic.Orders.Nil
open MeasureTheory Filter Topology
open scoped Classical BigOperators ComplexConjugate ENNReal
set_option autoImplicit false

variable {d : ℕ} {G : Model d} {X : Type} [TopologicalSpace X] [MeasurableSpace X]
variable {μ : Measure X} {π : X → G.Space} {F : X → ℂ} {B B' : G.Readout}

def Conditional (G : Model d) (μ : Measure X) (π : X → G.Space)
    (F : X → ℂ) (B : G.Readout) : Prop :=
  ∀ A : G.Readout, G.pairing A B = ∫ x, A (π x) * conj (F x) ∂μ

structure Lifts (G : Model d) (μ : Measure X) (π : X → G.Space) : Prop where
  cont : Continuous π
  mp : MeasurePreserving π μ G.haar
  lift : ∃ R : Vec d → X → X, Continuous (Function.uncurry R) ∧
    (∀ x, R 0 x = x) ∧ (∀ v, MeasurePreserving (R v) μ μ) ∧
    ∀ v x, π (R v x) = G.leftAction v (π x)

end Cyclic.Orders.Nil
end
