import DenomReturnDefs
import CoordCube

/-! Fixed-section geometric descent and the real quadratic conclusion. -/
noncomputable section
namespace Cyclic.Descent
open Counting Cube Coord
open Partners.Strip (H J)
set_option autoImplicit false

/-- The readout is linear in the chosen bounded representatives. -/
def Realization {U : Type} [AddCommGroup U] (M : ℕ) (f : U → ℝ) : Prop :=
  ∃ d ≤ M, ∃ G : Coord.Model d, (∀ i, G.w i ≤ 2) ∧ G.PresentationHeight 1 ∧
    ∃ r : U → Vec d, G.Polynomial r ∧ (∀ x, ‖r x‖ ≤ (2 : ℝ)^M) ∧
      ∃ L : Vec d →ₗ[ℝ] ℝ, ∀ x, f x = L (r x)

def Output {p j : ℕ} [NeZero p] (l m : ℕ) (A : H p j → Prop) (f : H p j → ℝ) : Prop :=
  ∃ g : H p j → ℝ, Realization m g ∧
    size (H p j)/2^l ≤ num (fun x => A x ∧ f x = g x)

def Statement : Prop :=
  ∃ (C : ℕ) (threshold : ℕ → ℕ), ∀ {n p j : ℕ} [NeZero p], 2 ≤ n → j ≤ n → Nat.Prime p →
    threshold n < p → ∀ (A : H p j → Prop) (f : H p j → ℝ),
    size (H p j)^4/2^n ≤ cubeCount A f → Output (n*C) (n^C) A f

end Cyclic.Descent
