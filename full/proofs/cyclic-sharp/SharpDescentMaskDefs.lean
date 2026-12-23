import SharpShortDefs
import GowersGrid
import GowersSlots
import ShortSampleBoolean

/-! Standard vertical four-cube parameters and product Haar laws. -/
noncomputable section
namespace Cyclic.Sharp.Vertical
open MeasureTheory UnitAddTorus Finset
open scoped Classical
set_option autoImplicit false

abbrev Vtx := Gowers.Slots 4
abbrev Coeff (k : ℕ) := Coord.Sampling.Terms 4 k
abbrev Mask (k d : ℕ) := Coeff k → Torus d
abbrev maskMeasure (k d : ℕ) : Measure (Mask k d) :=
  Measure.pi (fun _ : Coeff k => haar d)

def mask {k d : ℕ} (h : Mask k d) (w : Vtx) : Torus d :=
  ∑ i : Coeff k, if i.val ⊆ w then h i else 0

def weight (g : Vtx → ℂ) : ℂ := ∏ w, Gowers.twist w.card (g w)

def maskIntegral (k : ℕ) {d : ℕ} (f : Vtx → Torus d → ℂ) : ℂ :=
  ∫ h, weight (fun w => f w (mask h w)) ∂maskMeasure k d

def modes {d : ℕ} (f : Vtx → Torus d → ℂ) (q : Vtx → Z d) :=
  weight (fun w => mFourierCoeff (f w) (q w))

def monoIntegral (k : ℕ) {d : ℕ} (q : Vtx → Z d) : ℂ :=
  maskIntegral k (fun w => mFourier (q w))

end Cyclic.Sharp.Vertical
