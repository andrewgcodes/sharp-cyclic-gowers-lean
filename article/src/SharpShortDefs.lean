import SharpDefs
import Mathlib.Analysis.Fourier.AddCircleMulti

/-! Common Haar and finite-grid statements for both uniformity orders.
The volume used by mFourierCoeff is definitionally the product of the
normalized circle measures in haar d. -/
noncomputable section
namespace Cyclic.Sharp
open MeasureTheory UnitAddTorus
open scoped Classical BigOperators
set_option autoImplicit false

abbrev Torus (d : ℕ) := UnitAddTorus (Fin d)
abbrev haar (d : ℕ) : Measure (Torus d) :=
  Measure.pi (fun _ : Fin d => AddCircle.haarAddCircle (T := 1))
abbrev steps (k d : ℕ) : Measure (Fin k → Torus d) :=
  Measure.pi (fun _ : Fin k => haar d)

def torusAvg (k : ℕ) {d : ℕ} (f : Torus d → ℂ) : ℂ :=
  ∫ h, ∫ x, Gowers.cube (fun _ : Finset (Fin k) => f) h x ∂haar d ∂steps k d

def torusU (k : ℕ) {d : ℕ} (f : Torus d → ℂ) : ℝ :=
  ‖torusAvg k f‖ ^ ((2:ℝ)^k)⁻¹

def trig {d : ℕ} (S : Finset (Z d)) (c : Poly d) (x : Torus d) : ℂ :=
  ∑ m ∈ S, c m * mFourier m x

def FiniteRank (k j : ℕ) : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, 2 ≤ n → ∀ {d : ℕ} (S : Finset (Z d)), ∃ P : ℕ,
    ∀ (p : ℕ) [NeZero p], p.Prime → P ≤ p → ∀ c : Poly d,
      (∀ x, ‖synth p S c x‖ ≤ 1) → eps n ≤ Gowers.U k (synth p S c) →
      ∃ W ⊆ S, rank W ≤ C*n^j ∧ eps (C*n) ≤ mass c W

def ContinuousRank (k j : ℕ) : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, 2 ≤ n → ∀ {d : ℕ} (f : Torus d → ℂ),
    Continuous f → (∀ x, ‖f x‖ ≤ 1) → eps n ≤ torusU k f →
      ∃ W : Finset (Z d), rank W ≤ C*n^j ∧ eps (C*n) ≤ mass (mFourierCoeff f) W

lemma coeff_integral {d : ℕ} (f : Torus d → ℂ) (m : Z d) :
    mFourierCoeff f m = ∫ x, mFourier (-m) x * f x ∂haar d := rfl

end Cyclic.Sharp
end
