import OrdersMomentsExactFourDefs
import OrdersCoefficientsExactFourDefs

/-! Graph-to-quadratic interface. All Fourier transforms use the Gowers
convention, with conjugation on the shifted occurrence in delta. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Module Finset
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false

open Gowers
variable {p r d : ℕ}

namespace Skew
def total (A : Fin r → ZMod p) (b : Fin r → ℤ) : ℤ :=
  ∑ i, (A i).val * b i

def carry (a : ℤ) (t : ZMod p) := round ((a : ℝ) * center t)

def left (A : Fin r → ZMod p) (b : Fin r → ℤ) (t : ZMod p) : ZMod p :=
  ∑ i, carry (b i) t • A i

def right (A : Fin r → ZMod p) (b : Fin r → ℤ) (t : ZMod p) : ZMod p :=
  (carry (total A b) t : ZMod p) - ∑ i, carry (A i).val t • (b i : ZMod p)

structure Contains (U : Fin d → ZMod p) (A : Fin r → ZMod p) (b : Fin r → ℤ) : Prop where
  one : 1 ∈ Set.range U
  freqs : ∀ i, A i ∈ Set.range U
  coeffs : ∀ i, (b i : ZMod p) ∈ Set.range U
  sum : (total A b : ZMod p) ∈ Set.range U

def Test [NeZero p] (L : ℕ) (f : ZMod p → ℂ) (U : Fin d → ZMod p)
    (l : ZMod p → ZMod p) : Prop :=
  ∀ w : ZMod p → ℝ, (∀ y, 0 ≤ w y) → (𝔼 y, w y) = 1 →
    (∀ ξ, ∃ a : ℝ, 0 ≤ a ∧ (𝔼 y, (w y:ℂ) * chi ξ y) = (a:ℂ)) →
    (𝔼 y, if Bohr U (eps L) y then 0 else w y) ≤ eps L →
    ∃ α, eps L ≤ 𝔼 t, w t * ‖hat (delta t f) (l t + α)‖^2

end Skew

structure SymmetricData [NeZero p] (L : ℕ) (f : ZMod p → ℂ) (U : Fin d → ZMod p)
    (A : Fin r → ZMod p) (b : Fin r → ℤ) : Prop extends Skew.Contains U A b where
  symmetry : ∀ t, Bohr U (eps L) t → Skew.left A b t = Skew.right A b t
  test : Skew.Test L f U (Skew.left A b)

def SkewStep : Prop :=
  ∀ B : ℕ, 1 ≤ B → ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → ∃ R : ℕ,
    ∀ {p : ℕ} [Fact (Nat.Prime p)], R ≤ p → ∀ {d : ℕ}, d ≤ B*n^2 →
    ∀ (f : ZMod p → ℂ) (U : Fin d → ZMod p) (P : Finset (ZMod p)),
      Bdd f → (∀ h ∈ P, InBox U (B*n) h) →
      ∀ (D : ZMod p → Prop) (ξ : ZMod p → ZMod p), eps (B*n) ≤ Cube.pr D →
        RowMass (B*n) D f ξ P → GraphCover (B*n) D ξ U →
        ∃ d' ≤ C*n^2, ∃ r ≤ C*n^2, ∃ (V : Fin d' → ZMod p) (A : Fin r → ZMod p)
          (b : Fin r → ℤ), SymmetricData (C*n) f V A b

end Cyclic.Orders.NearFour.Exact
end
