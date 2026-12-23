import Mathlib.LinearAlgebra.Matrix.Rank

/-! Sparse coordinates for a two-step law with vector-valued centre.
The number of pairs is allowed to vary with the central coordinate. -/

noncomputable section
namespace Cyclic.Sharp.Sparse
open Finset
open scoped Classical Matrix
set_option autoImplicit false

variable {ι κ R : Type} {r : ℕ}
variable {C : ι → Matrix κ κ ℚ} {t : ι → ℕ}


/-- Matrix of the cross term t(x) s(y) in the target law. -/
def cross (a b : Fin r → κ → ℤ) : Matrix κ κ ℤ :=
  Matrix.of (fun j k => ∑ h, a h j * b h k)

/-- A single horizontal dilation clears the whole finite family. -/
structure Data (C : ι → Matrix κ κ ℚ) (t : ι → ℕ) where
  q : ℕ
  q_pos : 0 < q
  a : ∀ i, Fin (t i) → κ → ℤ
  b : ∀ i, Fin (t i) → κ → ℤ
  D : ι → Matrix κ κ ℤ
  D_eq : ∀ i j k, (D i j k : ℚ) = (q:ℚ)^2 * C i j k
  symm : ∀ i, (cross (a i) (b i) - D i)ᵀ = cross (a i) (b i) - D i

def Data.E (M : Data C t) (i : ι) : Matrix κ κ ℤ :=
  cross (M.a i) (M.b i) - M.D i

/-- The original horizontal coordinate is retained alongside the pairs. -/
structure Point (κ : Type) (t : ι → ℕ) (R : Type) where
  x : κ → R
  s : ∀ i, Fin (t i) → R
  tcoord : ∀ i, Fin (t i) → R
  v : ι → R

def Whole [Ring R] (x : R) := ∃ z : ℤ, x = (z:R)

def Lattice [Ring R] (w : Point κ t R) : Prop :=
  (∀ j, Whole (w.x j)) ∧ (∀ i h, Whole (w.s i h)) ∧
    (∀ i h, Whole (w.tcoord i h)) ∧ ∀ i, Whole (w.v i)

def target [CommRing R] (w u : Point κ t R) : Point κ t R where
  x := w.x + u.x
  s := w.s + u.s
  tcoord := w.tcoord + u.tcoord
  v := fun i => w.v i + u.v i + ∑ h, w.tcoord i h * u.s i h

variable [Fintype κ]

def lin [CommRing R] (a : κ → ℤ) (x : κ → R) := ∑ j, (a j : R) * x j

def bil [CommRing R] (E : Matrix κ κ ℤ) (x y : κ → R) :=
  ∑ j, ∑ k, (E j k : R) * x j * y k

def rationalBil [Field R] [CharZero R] (C : Matrix κ κ ℚ) (x y : κ → R) :=
  ∑ j, ∑ k, (C j k : R) * x j * y k

def correction [Field R] (E : Matrix κ κ ℤ) (x : κ → R) :=
  (bil E x x - ∑ j, (E j j : R) * x j) / 2

namespace Data
variable (M : Data C t)

def s [CommRing R] (x : κ → R) (i : ι) (h : Fin (t i)) := lin (M.b i h) x
def tcoord [CommRing R] (x : κ → R) (i : ι) (h : Fin (t i)) := lin (M.a i h) x

def central [Field R] (x : κ → R) (v : ι → R) (i : ι) :=
  v i + correction (M.E i) x

def embed [Field R] (x : κ → R) (v : ι → R) : Point κ t R :=
  ⟨x, M.s x, M.tcoord x, M.central x v⟩

/-- In original coordinates the cover has horizontal lattice q ℤ^κ. -/
def cover [Field R] (x : κ → R) (v : ι → R) : Point κ t R :=
  M.embed (fun j => x j / M.q) v

end Data
end Cyclic.Sharp.Sparse
end
