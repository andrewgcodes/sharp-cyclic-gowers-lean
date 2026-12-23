import SharpDefs
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral

/-! Four-point spectral weights over a possibly noncompact abelian base. -/
noncomputable section
namespace Cyclic.Sharp.Last
open MeasureTheory MeasureTheory.Measure
open scoped Classical BigOperators ENNReal
set_option autoImplicit false
variable {E : Type} [AddCommGroup E] [MeasurableSpace E] {r : ℕ}

def density (p : E → Z r → ℝ) (q : E × E) (x : E) : ℝ :=
  ∑' i : Z r, ∑' j : Z r, ∑' l : Z r,
    p x i * p (x+q.1) j * p (x+q.2) l * p (x+q.1+q.2) (j+l-i)

def energy (m : Measure E) (p : E → Z r → ℝ) : ℝ :=
  ∫ q : E × E, ∫ x, density p q x ∂m ∂m.prod m

structure Weights (m : Measure E) (p : E → Z r → ℝ) : Prop where
  meas : ∀ i, Measurable (fun x => p x i)
  nonneg : ∀ x i, 0 ≤ p x i
  summable : ∀ x, Summable (p x)
  bound : ∀ x, (∑' i, p x i) ≤ 1
  integrable : Integrable (fun x => ∑' i, p x i) m
  total : (∫ x, ∑' i, p x i ∂m) ≤ 1

end Cyclic.Sharp.Last
end
