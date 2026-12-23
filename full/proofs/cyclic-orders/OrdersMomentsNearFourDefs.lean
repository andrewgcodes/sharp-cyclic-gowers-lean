import OrdersNearFourDefs

/-! Positive empirical selector. The index type may be empty. A common
bit bound m replaces the count in all exponential factors. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Selector
open Finset
open scoped Classical BigOperators
set_option autoImplicit false

variable {I S Y : Type} [Fintype I] [Fintype S] [Fintype Y]

def score (g : S → ℝ) (φ : S → ℂ) := 𝔼 s, g s * (φ s).re
def sqDist (φ ψ : S → ℂ) := 𝔼 s, ‖φ s - ψ s‖ ^ 2
def distance (φ ψ : S → ℂ) := Real.sqrt (sqDist φ ψ)

def q (m : ℕ) := m + 2
def ρ (m : ℕ) (η : ℝ) := η / (100 * (m+2))
def A (m : ℕ) (η : ℝ) := 200 * (m+1) / η
def B (m : ℕ) (η : ℝ) := 1000 * (m+1) * (m+2) / η
def τ (m : ℕ) := Real.exp (-(20:ℝ) * (m+1))

def taper (m : ℕ) (R y : ℝ) :=
  max (Real.exp (-(20:ℝ) * (m+1) * (max (y-R) 0 / R)) - τ m) 0

def gate (m : ℕ) (η c : ℝ) := Real.exp (-A m η * max (η/3-c) 0)
def kernel (m : ℕ) (η d : ℝ) := Real.exp (-B m η * d)

def H (m : ℕ) (η : ℝ) (W : I → ℝ) (D : I → I → ℝ) (i : I) :=
  1 + ∑ j, W j * kernel m η (D i j)

def weight (m : ℕ) (η : ℝ) (W c : I → ℝ) (D : I → I → ℝ) (i : I) :=
  W i * gate m η (c i) / H m η W D i

def combine (w : I → ℝ) (out : I → ℂ) :=
  (∑ i, w i * (out i).re) / (1 + ∑ i, w i)

def weights (m : ℕ) (η R : ℝ) (y : I → ℝ) (g : S → ℝ) (φ : I → S → ℂ) :=
  weight m η (fun i => taper m R (y i)) (fun i => score g (φ i))
    (fun i j => distance (φ i) (φ j))

def update (m : ℕ) (η R : ℝ) (y : I → ℝ) (g : S → ℝ) (φ : I → S → ℂ) (out : I → ℂ) :=
  combine (weights m η R y g φ) out

def Packed (η B P : ℝ) (g : Y → ℝ) (φ : I → Y → ℂ) :=
  ∃ U : Finset (Finset I), (U.card:ℝ) ≤ P ∧
    (∀ i, η/5 ≤ score g (φ i) → ∃ u ∈ U, i ∈ u) ∧
    ∀ u ∈ U, ∀ i ∈ u, ∀ j ∈ u, ∀ y, ‖φ i y - φ j y‖ ≤ 1/B

def Adequate (η : ℝ) (g : Y → ℝ) (φ : I → Y → ℂ) (z : S → Y) :=
  (∀ i, |score (g ∘ z) (φ i ∘ z) - score g (φ i)| ≤ η/100) ∧
    ∀ i j, |sqDist (φ i ∘ z) (φ j ∘ z) - sqDist (φ i) (φ j)| ≤ (η/100)^2

end Cyclic.Orders.NearFour.Selector
end
