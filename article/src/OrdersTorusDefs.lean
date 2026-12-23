import OrdersDefs
import SharpShortStability
import SharpDenomRank
import SharpNetworkSplitFreq
import GowersGraph

/-! Partial Fourier coefficients on the orbits of a torus.
The averaging direction may have a kernel. -/
noncomputable section
namespace Cyclic.Orders.Toral
open MeasureTheory Sharp UnitAddTorus
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
variable {X : Type} [AddCommGroup X] [MeasurableSpace X] {J d t : ℕ}

abbrev Args (k : ℕ) (X : Type) := Fin k → X
abbrev law (m : Measure X) (k : ℕ) : Measure (Args k X) :=
  Measure.pi (fun _ : Fin k => m)

def avg (m : Measure X) (k : ℕ) (f : X → ℂ) :=
  ∫ h, ∫ x, Gowers.cube (fun _ : Word k => f) h x ∂m ∂law m k

def derivs (f : X → ℂ) (a : Args J X) (x : X) :=
  Gowers.cube (fun _ : Word J => f) a x

def partialCoeff (i : Torus t →+ X) (f : X → ℂ) (k : Z t) (x : X) :=
  mFourierCoeff (fun v => f (x+i v)) k

def power (m : Measure X) (i : Torus t →+ X) (f : X → ℂ) (k : Z t) :=
  ∫ x, ‖partialCoeff i f k x‖^2 ∂m

def energy (m : Measure X) (i : Torus t →+ X) (f : X → ℂ) :=
  ∫ x, ‖∫ v, f (x+i v) ∂haar t‖^2 ∂m

def score (m : Measure X) (i : Torus t →+ X) (F : Args J X → X → ℂ) :=
  ∫ a, energy m i (F a) ∂law m J

def squares (m : Measure X) (i : Torus t →+ X) (F : Args J X → X → ℂ) :=
  ∫ a, ∑' k, power m i (F a) k ^ 2 ∂law m J

structure Family (F : Args J X → X → ℂ) : Prop where
  meas : Measurable (Function.uncurry F)
  unit : ∀ a x, ‖F a x‖ ≤ 1
  test : ∃ D : X → X → ℂ, Measurable (Function.uncurry D) ∧ (∀ y x, ‖D y x‖ ≤ 1) ∧
    ∀ a y x, Gowers.delta y (F a) x = derivs (D y) a x

def chunk {H : Type} [AddCommGroup H] (i : H →+ X) (t : Args J X) (a : Args J H) : Args J X :=
  fun j => t j + i (a j)

def Samples (m : Measure X) : Prop :=
  ∀ (J : ℕ) {I : Type} [Fintype I] (S : I → Set (Args J X)),
    (∀ i, MeasurableSet (S i)) → ∀ ε : ℝ, 0 < ε →
    ∃ (H : Type) (_ : AddCommGroup H) (_ : Fintype H) (i : H →+ X) (t : Args J X),
      ∀ j, |Cube.pr (fun a => chunk i t a ∈ S j) - (law m J).real (S j)| ≤ ε

def Pick (J : ℕ) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ {n t : ℕ}, 2 ≤ n → ∀ {X : Type} [AddCommGroup X]
    [MeasurableSpace X] [MeasurableAdd₂ X] [MeasurableNeg X] (m : Measure X)
    [IsProbabilityMeasure m] [m.IsAddLeftInvariant], Samples m →
    ∀ (i : Torus t →+ X), Measurable i → ∀ F : Args J X → X → ℂ, Family F →
    eps n ≤ squares m i F →
    ∃ W : Finset (Z t), rank W ≤ C*n^C ∧
      eps (C*n) ≤ ∫ a, ∑ k ∈ W, power m i (F a) k ∂law m J

end Cyclic.Orders.Toral
end
