import GowersGlueDefs

/-! Geometric inputs to the prime theorem. These are explicit arguments,
not assumptions added to Lean. -/
noncomputable section
open Finset
open scoped BigOperators
namespace Cyclic.Gowers.Glue
set_option autoImplicit false

variable {α β : Type} {τ γ ε J L : ℝ}
variable {p k d m : ℕ} [NeZero p]

open scoped ComplexConjugate

abbrev Family := {H : Type} → [AddCommGroup H] → ℕ → (H → ℂ) → Prop
abbrev Geometry := {p k : ℕ} → [NeZero p] → ℕ → DistFn p k → Prop

def RealTest (T : Family) {H : Type} [AddCommGroup H] (B : ℕ) (F : H → ℝ) :=
  T B (fun x => (↑(F x) : ℂ))

def assembled [Fact (Nat.Prime p)] (F₃ : X p 3 → ℝ) (F₂ : X p 2 → ℝ)
    (a₃ : X p 3) (b₃ : Fin (copiesDiag 3) → ZMod p)
    (a₂ : X p 2) (b₂ : Fin (copiesDiag 2) → ZMod p) (ξ : ZMod p) (x : ZMod p) :=
  (↑(diagonalProduct F₃ a₃ b₃ x * diagonalProduct F₂ a₂ b₂ x) : ℂ) * conj (chi ξ x)

structure ProductInput (T : Family) : Prop where
  mono : ∀ {H : Type} [AddCommGroup H] {B B' : ℕ} {F : H → ℂ},
    T B F → B ≤ B' → T B' F
  conjugate : ∀ {H : Type} [AddCommGroup H] {B : ℕ} {F : H → ℂ},
    T B F → T B (fun x => star (F x))
  product : ∃ c : ℕ, ∀ {p B : ℕ} [Fact (Nat.Prime p)], 3 < p → 2 ≤ B →
    ∀ {F₃ : X p 3 → ℝ} {F₂ : X p 2 → ℝ}, RealTest T B F₃ → RealTest T B F₂ →
    ∀ (a₃ : X p 3) (b₃ : Fin (copiesDiag 3) → ZMod p)
      (a₂ : X p 2) (b₂ : Fin (copiesDiag 2) → ZMod p) (ξ : ZMod p),
      T (B^c) (assembled F₃ F₂ a₃ b₃ a₂ b₂ ξ)

structure GeometryInput (D : Geometry) (T : Family) : Prop where
  mono : ∀ {p k A B : ℕ} [NeZero p] {ρ : DistFn p k}, D A ρ → A ≤ B → D B ρ
  descriptor : ∃ C c : ℕ, ∃ threshold : ℕ → ℕ,
    ∀ {n p d : ℕ} [NeZero p], 2 ≤ n → d ≤ 2 → Nat.Prime p → threshold n < p →
    Descriptor p d (2^n) C (D (n^c))
  partitions : ∀ {p k B : ℕ} [NeZero p] {ε : ℝ}, 2 ≤ B → 1/(2:ℝ)^B ≤ ε →
    Partitions (p := p) (k := k) (D B) ε (2^(B^15)) (2^(B^15))
  realizes : ∀ {p d B m : ℕ} [NeZero p] {L : ℝ}, 2 ≤ B → d+1 ≤ 3 → m ≤ B →
    0 ≤ L → L ≤ (2:ℝ)^B →
    Realizes (p := p) (d := d) (D B) m L (RealTest T (B^30))

def PrimeConclusion (T : Family) : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, 2 ≤ n → ∃ P : ℕ,
    PrimeBound (fun p => T (H := ZMod p) (n^C)) P (1/(2:ℝ)^n) (1/(2:ℝ)^(n*C))

end Cyclic.Gowers.Glue
