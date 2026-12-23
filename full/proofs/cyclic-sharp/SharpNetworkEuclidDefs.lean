import SharpDefs
import Mathlib.Data.Pi.Interval
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.Pi

noncomputable section
namespace Cyclic.Sharp.Euclid
open Finset Filter MeasureTheory
open scoped Classical Pointwise BigOperators Topology
set_option autoImplicit false
variable {d n R m : ℕ}

abbrev E (d : ℕ) := Fin d → ℝ

def triple (a b c e : ℝ) := min (min (b*c*e) (a*c*e)) (min (a*b*e) (a*b*c))

def dens (p : E d → ℝ) (x y z : E d) := triple (p x) (p y) (p z) (p (y+z-x))

def mesh (m : ℕ) (i : Z d) : E d := fun j => (i j : ℝ) / m

def tile (d R m : ℕ) : Finset (Z d) :=
  Icc (fun _ => -((R*m:ℕ):ℤ)) (fun _ => ((R*m:ℕ):ℤ))

def sum1 (p : E d → ℝ) (R m : ℕ) := (∑ i ∈ tile d R m, p (mesh m i)) / (m:ℝ)^d

def sum3 (p : E d → ℝ) (R m : ℕ) :=
  (∑ i ∈ tile d R m, ∑ j ∈ tile d R m, ∑ k ∈ tile d R m,
    dens p (mesh m i) (mesh m j) (mesh m k)) / ((m:ℝ)^d)^3

def Quadrature : Prop :=
  ∀ {d : ℕ} (p : E d → ℝ), Continuous p → HasCompactSupport p → (∀ x, 0 ≤ p x) →
    ∃ R : ℕ, Tendsto (sum1 p R) atTop (𝓝 (∫ x, p x)) ∧
      Tendsto (sum3 p R) atTop (𝓝 (∫ x, ∫ y, ∫ z, dens p x y z)) ∧
      ∀ m : ℕ, 0 < m → ∀ i : Z d, i ∉ tile d R m → p (mesh m i) = 0

def Rank : Prop :=
  ∃ C : ℕ, ∀ {d n : ℕ}, 2 ≤ n → ∀ p : E d → ℝ, Continuous p → HasCompactSupport p →
    (∀ x, 0 ≤ p x) → (∫ x, p x) ≤ 1 → eps n ≤ (∫ x, ∫ y, ∫ z, dens p x y z) → d ≤ C*n

end Cyclic.Sharp.Euclid
end
