import GowersExtraction
import GowersDiagonal
import Sampling

/-! Geometric interfaces for finite analytic gluing. All distances here can
already include the scale in a fibre Lipschitz estimate. -/

noncomputable section
open Finset
open scoped BigOperators
namespace Cyclic.Gowers.Glue
open Counting
set_option autoImplicit false

abbrev X (p k : ℕ) := Fin k → ZMod p
abbrev DistFn (p k : ℕ) := X p k → X p k → ℝ
abbrev Seeds (p k m : ℕ) := Fin k → Fin m → ZMod p
abbrev Rows (k m : ℕ) := Fin k → Finset (Fin m)

variable {p k d m : ℕ} [NeZero p]

def axis (i : Fin (d+1)) (a : X p d) (y : ZMod p) : X p (d+1) :=
  i.insertNth (α := fun _ => ZMod p) y a

def cosine (b y : ZMod p) : ℝ := (chi b y).re

def unit {α : Type} (F : α → ℝ) : Prop := ∀ x, |F x| ≤ 1

def rate (K : ℝ) (n : ℕ) : ℝ := 1 / K ^ n

/-- The graph threshold from an input correlation at least K^{-n}. -/
def graphExp (n : ℕ) := 2*n + 4
def selExp (C n : ℕ) := graphExp n * (C+2)
def middleExp (C : ℕ) := 2 * (selExp C 1 + 1)
def lastExp (C : ℕ) := selExp C (middleExp C)
def maxGraph (C : ℕ) := graphExp (lastExp C)
def pairExp (C : ℕ) := selExp C (lastExp C)
def errorExp (C : ℕ) := pairExp C + 3
def outExp (C : ℕ) := 2 * (pairExp C + 1)

/-- Input from quadratic agreement and the fibre descriptor. The third
difference hypothesis uses exactly the real internal cube count. -/
def Descriptor (p d : ℕ) [NeZero p] (K : ℝ) (C : ℕ) (D : DistFn p (d+1) → Prop) : Prop :=
  ∀ (i : Fin (d+1)) (n : ℕ), 1 ≤ n → n ≤ maxGraph C →
  ∀ (A : X p d → Prop) (ξ : X p d → ZMod p) (g₀ : X p d → ℝ),
    (∀ a, ∃ z : ℤ, (p:ℝ) * g₀ a = (z:ℝ)) →
    (∀ a y, e (g₀ a * (y : ZMod p).val) = chi (ξ a) y) →
    size (X p d)^4 / graphK (rate K n) ≤ Cube.cubeCount A g₀ →
    ∃ (U : X p d → Prop) (ρ : DistFn p (d+1)), (∀ a, U a → A a) ∧
      rate K (n*C) ≤ Cube.pr U ∧ D ρ ∧
      ∀ a, U a → ∀ y y', |cosine (ξ a) y - cosine (ξ a) y'| ≤
        ρ (axis i a y) (axis i a y')

structure Weights (α : Type) where
  J : ℕ
  w : α → Fin J → ℝ
  nonneg : ∀ x j, 0 ≤ w x j
  total : ∀ x, ∑ j, w x j = 1

def Partitions (D : DistFn p k → Prop) (ε J L : ℝ) : Prop :=
  ∀ ρ, D ρ → ∃ W : Weights (X p k), (W.J:ℝ) ≤ J ∧
    (∀ x y j, 0 < W.w x j → 0 < W.w y j → ρ x y ≤ ε) ∧
    ∀ x y j, |W.w x j - W.w y j| ≤ L * ρ x y

def pattern (Y : Seeds p k m) (i : Fin k) (b : Bool) (ω : Rows k m) (x : X p k) : X p k :=
  fun j => if j < i ∨ (j = i ∧ b = true) then CyclicSampling.sample (ω j) (Y j) else x j

def ArrayBound (ρ : Fin k → DistFn p k) (Y : Seeds p k m) (B₀ : X p k → ℝ) (L : ℝ) : Prop :=
  ∀ x y r, 0 ≤ r →
    (∀ i b ω, ρ i (pattern Y i b ω x) (pattern Y i b ω y) ≤ r) →
    |B₀ x - B₀ y| ≤ L * r

def remove (i : Fin k) (u : ZMod p) (B₀ : X p k → ℝ) (x : X p k) : ℝ :=
  B₀ (Function.update x i u) * B₀ (Function.update x i (u+x i))

/-- Interface for geometric realization of the sampled readout. -/
def Realizes (D : DistFn p (d+1) → Prop) (m : ℕ) (L : ℝ) (R : (X p (d+1) → ℝ) → Prop) : Prop :=
  ∀ (ρ : Fin (d+1) → DistFn p (d+1)) (Y : Seeds p (d+1) m)
    (B₀ : X p (d+1) → ℝ) (u : ZMod p), (∀ i, D (ρ i)) → unit B₀ →
    ArrayBound ρ Y B₀ L → R (remove 0 u B₀)

end Cyclic.Gowers.Glue
