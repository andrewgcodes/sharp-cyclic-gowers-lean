import PartnersStripDefs

/-! The return theorem on the auxiliary group, and its fixed-section
form for the geometric realization. -/

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic.Denom.Return
open Counting Cube Partners
open Partners.Strip (H J ρ Z)
set_option autoImplicit false

variable {p j n m l d e k a b c : ℕ}

variable [NeZero p]

def rep (x : H p j) : J p j := fun i => (x i).val
def slice (l x : H p j) : J p j := rep x + p • rep l

def Expansion (m : ℕ) (g : J p j → ℝ) : Prop :=
  ∃ d ≤ m, ∃ e ≤ m, ∃ (X Y : Fin d → H p j → ℚ) (α : Fin d → ℝ)
    (s : Fin d → J p j) (Q : J p j → Fin e → ℚ) (L : (Fin e → ℚ) →ₗ[ℚ] ℝ),
    (∀ i, Strip.Char m (X i)) ∧ (∀ i, Strip.Char m (Y i)) ∧
    (∀ x i, |Q x i| ≤ (2:ℚ)^m) ∧ (∀ u i, ∃ z : ℤ, delta Q u i = (z:ℚ)) ∧
    ∀ z, g z = (∑ i, Z (X i) (Y i) (z+s i) • α i) + L (Q z)

def Output (l m : ℕ) (A : H p j → Prop) (f : H p j → ℝ) : Prop :=
  ∃ g : J p j → ℝ, Expansion m g ∧
    size (J p j)/2^l ≤ num (fun z => A (ρ p j z) ∧ f (ρ p j z) = g z)

def Fixed (l m : ℕ) (A : H p j → Prop) (f : H p j → ℝ) : Prop :=
  ∃ (w : H p j) (g : J p j → ℝ), Expansion m g ∧
    size (H p j)/2^l ≤ num (fun x => A x ∧ f x = g (slice w x))

def Statement : Prop :=
  ∃ (C : ℕ) (threshold : ℕ → ℕ), ∀ {n p j : ℕ} [NeZero p], 2 ≤ n → Nat.Prime p →
    threshold n < p → ∀ (A : H p j → Prop) (f : H p j → ℝ),
    size (H p j)^4/2^n ≤ cubeCount A f → Output (n*C) (n^C) A f

def FixedStatement : Prop :=
  ∃ (C : ℕ) (threshold : ℕ → ℕ), ∀ {n p j : ℕ} [NeZero p], 2 ≤ n → Nat.Prime p →
    threshold n < p → ∀ (A : H p j → Prop) (f : H p j → ℝ),
    size (H p j)^4/2^n ≤ cubeCount A f → Fixed (n*C) (n^C) A f

end Cyclic.Denom.Return
end
