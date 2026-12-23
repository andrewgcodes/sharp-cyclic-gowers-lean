import SharpDefs
import CoordTarget

/-! Interfaces for transferring a finite family of tests at prime order.
The intermediate curve lives on the integers. No lattice period is
assumed for it or for its image in a new coordinate model. -/
noncomputable section
namespace Cyclic.Sharp.Transfer
open Coord
open scoped BigOperators ComplexConjugate
set_option autoImplicit false

/-- A realization on the integer representatives of a prime cyclic test. -/
def Lifted {p : ℕ} (D : ℕ) (L : ℝ) (g : ZMod p → ℂ) : Prop :=
  ∃ d ≤ D, ∃ G : Model d, G.Rationality 2 ∧ G.PresentationHeight 2 ∧
    ∃ u : ℤ → Vec d, G.Curve u ∧ ∃ F, G.Decoder 1 L F ∧ ∀ x, F (u x.val) = g x

def Prime : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, 2 ≤ n → ∃ (L : ℝ) (P : ℕ), 0 ≤ L ∧
    ∀ (p : ℕ) [NeZero p], Nat.Prime p → P ≤ p → ∀ f : ZMod p → ℂ,
      (∀ x, ‖f x‖ ≤ 1) → eps n ≤ Gowers.U 4 f →
      ∃ g, Lifted (C*n^2) L g ∧ eps (C*n) ≤ ‖𝔼 x, f x * conj (g x)‖

/-- A model and a fixed readout from the finite family. -/
structure Source where
  d : ℕ
  G : Model d
  F : Vec d → ℂ

/-- Integer-curve realization on a possibly different lattice. Only
the readout, not the lifted points, has to descend to the old lattice. -/
def Source.Cover (s : Source) (D : ℕ) : Prop :=
  s.G.Invariant s.F ∧ ∃ d ≤ D, ∃ G : Model d,
    G.Rationality 2 ∧ G.PresentationHeight 2 ∧ ∃ L : ℝ, 0 ≤ L ∧
      ∃ F, G.Decoder 1 L F ∧ ∀ u : ℤ → Vec s.d, s.G.Curve u →
        ∃ v : ℤ → Vec d, G.Curve v ∧ ∀ k, F (v k) = s.F (u k)

/-- Both the family and its geometric realizations are chosen before p. -/
def FinitePrime : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, 2 ≤ n → ∃ (S : Finset Source) (P : ℕ),
    (∀ s ∈ S, s.Cover (C*n^2)) ∧
    ∀ (p : ℕ) [NeZero p], Nat.Prime p → P ≤ p → ∀ f : ZMod p → ℂ,
      (∀ x, ‖f x‖ ≤ 1) → eps n ≤ Gowers.U 4 f →
      ∃ s ∈ S, ∃ u : ZMod p → Vec s.d, s.G.Polynomial u ∧
        eps (C*n) ≤ ‖𝔼 x, f x * conj (s.F (u x))‖

end Cyclic.Sharp.Transfer
