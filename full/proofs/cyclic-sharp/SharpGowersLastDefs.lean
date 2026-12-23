import SharpDenomLastDefs
import SharpGowersSectionFourier

/-! Two fields on a torus bundle, their correlation, and the squared
Fourier coefficients of the first field. -/
noncomputable section
open MeasureTheory Filter UnitAddTorus
open scoped ENNReal ComplexConjugate
namespace Cyclic.Sharp.Last
set_option autoImplicit false
variable {E : Type} [MeasurableSpace E] {r : ℕ}
variable {m : Measure E} {F G : E → Torus r → ℂ}

def wave (F G : E → Torus r → ℂ) (w : Torus r) (x : E) :=
  ∫ v, F x v * conj (G x (v+w)) ∂haar r

def power (F : E → Torus r → ℂ) (x : E) (k : Z r) :=
  ‖mFourierCoeff (F x) k‖^2

structure Field (m : Measure E) (F : E → Torus r → ℂ) : Prop where
  meas : Measurable (Function.uncurry F)
  unit : ∀ x v, ‖F x v‖ ≤ 1
  integrable : Integrable (fun x => ∫ v, ‖F x v‖^2 ∂haar r) m
  total : (∫ x, ∫ v, ‖F x v‖^2 ∂haar r ∂m) ≤ 1

end Cyclic.Sharp.Last
