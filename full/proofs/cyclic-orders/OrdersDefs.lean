import SharpDefs
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Sparse rational rank in arbitrary order on finite abelian groups.
The density scale is dyadic and all constants precede the group. -/
noncomputable section
namespace Cyclic.Orders
open Finset Sharp
open scoped Classical BigOperators
set_option autoImplicit false

abbrev Word (d : ℕ) := Finset (Fin d)
abbrev Params (d : ℕ) (H : Type) := (Fin d → H) × H
variable {d k m n : ℕ} {H V : Type} [AddCommGroup H] [AddCommGroup V] [Module ℚ V]

def slot (w : Word d) (x : Params d H) := Gowers.vertex x.1 x.2 w

def alt (q : Word d → V) := ∑ w : Word d, ((-1 : ℤ)^w.card) • q w
def inside (A : H → Prop) (x : Params d H) := ∀ w, A (slot w x)
def exactCube (A : H → Prop) (q : H → V) (x : Params d H) :=
  inside A x ∧ alt (fun w => q (slot w x)) = 0

def low (k : ℕ) (q : Word d → V) : Prop :=
  ∃ c : Word d → V, (∀ s, k ≤ s.card → c s = 0) ∧ ∀ w, q w = ∑ s ∈ w.powerset, c s

def full (k : ℕ) (A : H → Prop) (q : H → V) (x : Params d H) :=
  inside A x ∧ low k (fun w => q (slot w x))

def apart (u v : Word d) : Prop :=
  d+1 ≤ 3*((u \ v) ∪ (v \ u)).card ∧ 3*((u \ v) ∪ (v \ u)).card ≤ 2*(d+1)

def spread (w : Fin m → Word d) := ∀ i j, i ≠ j → apart (w i) (w j)

structure Code (k d m : ℕ) where
  bits : Fin m → Word d
  sep : spread bits
  coeff : Fin m → ℚ
  nz : ∀ i, coeff i ≠ 0
  many : 2 ≤ m
  rel : ∀ {V : Type} [AddCommGroup V] [Module ℚ V] (q : Word d → V),
    low k q → ∑ i, coeff i • q (bits i) = 0

def On (q : H → V) (S : H → Prop) (R : ℕ) :=
  ∃ W : Submodule ℚ V, Module.Finite ℚ W ∧ Module.finrank ℚ W ≤ R ∧ ∀ x, S x → q x ∈ W

def Sparse (k : ℕ) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ {n : ℕ}, 2 ≤ n → ∀ {H V : Type}
    [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]
    (A : H → Prop) (q : H → V),
    eps n ≤ Cube.pr (exactCube (d := k) A q) →
    ∃ S : H → Prop, (∀ x, S x → A x) ∧ eps (C*n) ≤ Cube.pr S ∧ On q S (C*n^C)

def sublaw {Ω : Type} [Fintype Ω] (μ ν : Law Ω) :=
  ∀ x, 0 < μ.mass x → 0 < ν.mass x

def divAt {Ω B : Type} [Fintype Ω] [Fintype B] (μ ν : Law Ω) (f : Ω → B) :=
  (μ.map f).KL (ν.map f)

def Contract {Ω B : Type} [Fintype Ω] [Fintype B] (ν : Law Ω)
    (X : Fin m → Ω → B) (α : ℝ) : Prop :=
  ∀ μ : Law Ω, sublaw μ ν → ∀ i j, i ≠ j →
    α * (divAt μ ν (X i) + divAt μ ν (X j)) ≤ μ.KL ν

def Supported {Ω : Type} [Fintype Ω] (ν : Law Ω) (E : Ω → Prop) : Prop :=
  ∀ x, 0 < ν.mass x → E x

def DiffList {H V : Type} [AddCommGroup H] [AddCommGroup V] [Module ℚ V]
    (q : H → V) (B : H → H → Prop) (L R : ℕ) :=
  ∀ u : H, ∃ W : Fin L → Submodule ℚ V, (∀ t, Module.Finite ℚ (W t)) ∧
    (∀ t, Module.finrank ℚ (W t) ≤ R) ∧ ∀ x, B u x → ∃ t, q (x+u)-q x ∈ W t

end Cyclic.Orders
end
