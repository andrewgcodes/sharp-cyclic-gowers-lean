import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! Normalized finite Gowers averages. Vertices are subsets of the coordinate set. -/

noncomputable section
open Finset
open scoped BigOperators ComplexConjugate
namespace Cyclic.Gowers
set_option autoImplicit false

variable {H : Type} [AddCommGroup H] [Fintype H] {d : ℕ}

def e (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * t)

def twist (n : ℕ) (z : ℂ) : ℂ := if n % 2 = 0 then z else conj z

def delta (h : H) (f : H → ℂ) (x : H) : ℂ := f x * conj (f (x+h))

def vertex (h : Fin d → H) (x : H) (w : Finset (Fin d)) : H :=
  x + ∑ i ∈ w, h i

def cube (F : Finset (Fin d) → H → ℂ) (h : Fin d → H) (x : H) : ℂ :=
  ∏ w, twist w.card (F w (vertex h x w))

def mixed (F : Finset (Fin d) → H → ℂ) : ℂ := 𝔼 h, 𝔼 x, cube F h x

def U (d : ℕ) (f : H → ℂ) : ℝ :=
  ‖mixed (fun _ : Finset (Fin d) => f)‖ ^ ((2 : ℝ)^d)⁻¹

def S (f : H → ℝ) (h : Fin d → H) : ℝ :=
  𝔼 x, ∏ w, f (vertex h x w)

end Cyclic.Gowers
