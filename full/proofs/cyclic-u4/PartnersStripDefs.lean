import ShortLiftChar
import Mathlib.Data.ZMod.Basic

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic.Partners.Strip
open Counting Cube
set_option autoImplicit false


abbrev H (p j : ℕ) := Fin j → ZMod p
abbrev J (p j : ℕ) := H (p^2) j

def ρ (p j : ℕ) : J p j →+ H p j :=
  AddMonoidHom.mk' (fun z i => ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) (z i))
    (fun x y => funext fun i => map_add _ (x i) (y i))

theorem ρ_surjective (p j : ℕ) : Function.Surjective (ρ p j) := by
  intro x
  choose z hz using fun i => ZMod.castHom_surjective (dvd_pow_self p (by decide : 2 ≠ 0)) (x i)
  exact ⟨z,funext hz⟩

variable {G : Type} [AddCommGroup G] {p j : ℕ}

def Char (m : ℕ) (X : G → ℚ) : Prop :=
  X 0 = 0 ∧ (∀ x, |X x| ≤ (2:ℚ)^m) ∧ ∀ x y, ∃ a : ℤ, defect X x y = (a:ℚ)

def X₀ (X : H p j → ℚ) (z : J p j) : ℚ := ∑ i, (z i).val • X (Pi.single i 1)

/-- The second factor is integral. Thus replacing a linear representative
of Y by its bounded lift does not change the fractional part. -/
def Z (X Y : H p j → ℚ) (z : J p j) : ℚ :=
  Int.fract (Y (ρ p j z) * (X (ρ p j z) - X₀ X z))

def Model [NeZero p] (m : ℕ) (g' : H p j → ℝ) : Prop :=
  ∃ d ≤ m, ∃ e ≤ m, ∃ (X Y : Fin d → H p j → ℚ) (α : Fin d → ℝ)
    (Q : J p j → Fin e → ℚ) (L : (Fin e → ℚ) →ₗ[ℚ] ℝ) (t : J p j → ℝ),
    (∀ i, Char m (X i)) ∧ (∀ i, Char m (Y i)) ∧
    (∀ x i, |Q x i| ≤ (2:ℚ)^m) ∧ (∀ b i, ∃ a : ℤ, delta Q b i = (a:ℚ)) ∧
    len (values t) ≤ (2:ℝ)^m ∧
    pr (fun z => g' (ρ p j z) ≠ (∑ i, Z (X i) (Y i) z • α i) + L (Q z) + t z) ≤ 1/100

def Description [NeZero p] (l m : ℕ) (A : H p j → Prop) (f : H p j → ℝ) : Prop :=
  ∃ (g g' : H p j → ℝ) (F : Finset (H p j → ℝ)) (D : Finset ℝ) (W : H p j → H p j → ℝ),
    size (H p j) / 2^l ≤ num (fun x => A x ∧ g x = f x) ∧
    len F ≤ (2:ℝ)^l ∧ len D ≤ (2:ℝ)^l ∧ errors F ⊆ D ∧ parts g F D ∧
    (∀ x, W x ∈ F) ∧ (∀ x, g' x = g x - W x x) ∧ Model m g'

def Statement : Prop :=
  ∃ (C : ℕ) (threshold : ℕ → ℕ), ∀ {n p j : ℕ} [NeZero p], 2 ≤ n → Nat.Prime p →
    threshold n < p → ∀ (A : H p j → Prop) (f : H p j → ℝ),
    size (H p j)^4/2^n ≤ cubeCount A f → Description (n*C) (n^C) A f

#print axioms ρ_surjective

end Cyclic.Partners.Strip
end
