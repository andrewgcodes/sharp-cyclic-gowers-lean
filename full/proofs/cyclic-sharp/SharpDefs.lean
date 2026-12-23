import GowersCorrelation
import CubeHierarchy
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Common finite Fourier conventions for the sharp rank estimates. -/
noncomputable section
namespace Cyclic.Sharp
open Finset
open scoped Classical Pointwise BigOperators ComplexConjugate
set_option autoImplicit false

abbrev Z (d : ℕ) := Fin d → ℤ
abbrev Grid (p d : ℕ) := Fin d → ZMod p
abbrev Endo (p d : ℕ) := Grid p d →+ Grid p d
abbrev Poly (d : ℕ) := (Z d) → ℂ
abbrev VecQ (d : ℕ) := Fin d → ℚ

variable {p d : ℕ}

def rat (k : Z d) : VecQ d := fun i => k i
def rank (S : Finset (Z d)) := Module.finrank ℚ (Submodule.span ℚ (rat '' (S : Set (Z d))))
def red (p : ℕ) (k : Z d) : Grid p d := fun i => k i
def diff (S : Finset (Z d)) := S-S
def honest (p : ℕ) (S : Finset (Z d)) : Prop := ∀ k ∈ S, red p k = 0 → k = 0

def clear (p : ℕ) (S : Finset (Z d)) : Prop :=
  honest p (diff S) ∧ honest p (diff (diff S)) ∧
  honest p (diff (diff (diff S))) ∧ honest p (diff (diff (diff (diff S)))) ∧
  honest p (diff (diff (diff (diff (diff S)))))

def eps (n : ℕ) : ℝ := 1/(2:ℝ)^n

variable [NeZero p]
def char (k : Grid p d) (x : Grid p d) : ℂ := ∏ i, Gowers.chi (k i) (x i)
def phase (k : Z d) (x : Grid p d) : ℂ := char (red p k) x
def hat (f : Grid p d → ℂ) (k : Z d) : ℂ := 𝔼 x, f x * conj (phase k x)
def synth (p : ℕ) [NeZero p] (S : Finset (Z d)) (c : Poly d) (x : Grid p d) : ℂ :=
  ∑ k ∈ S, c k * phase k x
def mass (c : Poly d) (S : Finset (Z d)) := ∑ k ∈ S, ‖c k‖^2
def kills (A : Endo p d) (X : Finset (Z d)) : Prop := ∀ k ∈ X, ∀ x, phase k (A x) = 1
def avg (A : Endo p d) (f : Grid p d → ℂ) (x : Grid p d) := 𝔼 t, f (x + A t)
def energy (A B : Endo p d) (f : Grid p d → ℂ) : ℝ :=
  𝔼 z, Gowers.U 2 (avg (A.comp B) (Gowers.delta (A z) f)) ^ 4

def Cuts (p : ℕ) [NeZero p] (S : Finset (Z d)) : Prop :=
  ∀ X ⊆ diff (diff S), ∃ A : Endo p d, kills A X ∧
    ∀ Y ⊆ diff S, ∃ B : Endo p d, kills (A.comp B) Y ∧
    ∃ T : Z d →+ Z d, (∀ k x, phase k (A (B x)) = phase (T k) x) ∧
      honest p ((diff (diff S)).image T) ∧
      ∀ W : Finset (Z d), rank (S.filter (fun m => T m ∈ W)) ≤ rank X + rank Y + rank W

end Cyclic.Sharp
