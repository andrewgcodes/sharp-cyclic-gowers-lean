import SharpDefs
import Mathlib.MeasureTheory.Measure.Prod

noncomputable section
open MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace Cyclic.Sharp.Euclid
set_option autoImplicit false

abbrev Four (G : Type) := G × G × G × G
abbrev Three (G : Type) := G × G × G

variable {G : Type}

def omit1 (z : Four G) : Three G := (z.2.1, z.2.2.1, z.2.2.2)
def omit2 (z : Four G) : Three G := (z.1, z.2.2.1, z.2.2.2)
def omit3 (z : Four G) : Three G := (z.1, z.2.1, z.2.2.2)
def omit4 (z : Four G) : Three G := (z.1, z.2.1, z.2.2.1)

variable [AddCommGroup G] [MeasurableSpace G]

/-- A subprobability law on additive quadruples with all three-variable
marginals dominated by the same product law. -/
structure Coupling (μ : Measure G) (ν : Measure (Four G)) (n : ℕ) : Prop where
  total : μ Set.univ ≤ 1
  mass : ENNReal.ofReal (eps n) ≤ ν Set.univ
  support : ∀ᵐ z ∂ν, z.1 - z.2.1 - z.2.2.1 + z.2.2.2 = 0
  marginal1 : ν.map omit1 ≤ μ.prod (μ.prod μ)
  marginal2 : ν.map omit2 ≤ μ.prod (μ.prod μ)
  marginal3 : ν.map omit3 ≤ μ.prod (μ.prod μ)
  marginal4 : ν.map omit4 ≤ μ.prod (μ.prod μ)

end Cyclic.Sharp.Euclid
end
