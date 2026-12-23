import SharpCoordHaarSplit
import SharpDenomVerticalMatrix

/-! Fourier coefficients of the two vertical blocks on a real horizontal lift. -/
noncomputable section
namespace Cyclic.Sharp.Vertical
open Coord MeasureTheory UnitAddTorus
open scoped Matrix ComplexConjugate
set_option autoImplicit false
variable {d : ℕ} (G : Model d)

def topMode (f : G.Space → ℂ) (a : Horiz G) (χ : Z (count G 3))
    (x : Torus (count G 2)) : ℂ :=
  mFourierCoeff (fun z => f (Q G a x z)) χ

def mode (f : G.Space → ℂ) (a : Horiz G) (l : Z (count G 2)) (χ : Z (count G 3)) : ℂ :=
  mFourierCoeff (topMode G f a χ) l

def modePhase (χ : Z (count G 3)) (n : Z (count G 1)) (u : Horiz G × Z (count G 2)) :=
  pairing (u.2 + M G χ *ᵥ n) (w₂ G u.1 (realZ n)) + pairing χ (w₃ G u.1 (realZ n))

def modeNorm (f : G.Space → ℂ) (χ : Z (count G 3)) (x : Ext (M G χ)) :=
  ‖mode G f (Ext.rep x.base) x.label χ‖

def topIntegral (f : G.Space → ℂ) (χ : Z (count G 3)) : ℂ :=
  ∫ a, ∫ b, weight (fun w => topMode G f (realMask a w) χ (mask b w))
    ∂maskMeasure 2 (count G 2) ∂maskMeasure 1 (count G 1)

def topMass (f : G.Space → ℂ) (χ : Z (count G 3)) : ℝ :=
  ∫ a, ∫ x, ‖topMode G f (Ext.rep a) χ x‖^2 ∂haar (count G 2) ∂haar (count G 1)

lemma topMode_eq (f : G.Space → ℂ) (a : Horiz G) (χ : Z (count G 3))
    (x : Torus (count G 2)) :
    topMode G f a χ x = ∫ z, f (Q G a x z) * conj (mFourier χ z) ∂haar (count G 3) := by
  rw [topMode,coeff_integral]
  simp only [mFourier_neg,mul_comm]

lemma mode_eq (f : G.Space → ℂ) (a : Horiz G) (l : Z (count G 2)) (χ : Z (count G 3)) :
    mode G f a l χ = ∫ x, topMode G f a χ x * conj (mFourier l x) ∂haar (count G 2) := by
  rw [mode,coeff_integral]
  simp only [mFourier_neg,mul_comm]

end Cyclic.Sharp.Vertical
