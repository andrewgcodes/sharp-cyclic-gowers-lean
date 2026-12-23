import OrdersFibreExactFourDefs
import GowersGraph

/-! The kernel budgets n and L are the input precision and the output
bit count. All Fourier averages have positive sign. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Finset Gowers
open Sharp (eps)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p d : ℕ}

def InBox (U : Fin d → ZMod p) (L : ℕ) (ξ : ZMod p) :=
  ∃ c : Fin d → ℤ, (∀ i, (c i).natAbs ≤ 2^L) ∧ ξ = ∑ i, c i • U i

structure Kernel [NeZero p] (U : Fin d → ZMod p) (n L : ℕ) (w : ZMod p → ℝ) : Prop where
  pos : ∀ y, 0 < w y
  mean : (𝔼 y, w y) = 1
  fourier : ∀ ξ, ∃ a : ℝ, 0 ≤ a ∧ (𝔼 y, (w y:ℂ) * chi ξ y) = (a:ℂ)
  support : ∀ ξ, (𝔼 y, (w y:ℂ) * chi ξ y) ≠ 0 → InBox U L ξ
  leakage : (𝔼 y, if Bohr U (eps n) y then 0 else w y) ≤ eps n
  logLip : ∀ {r : ℝ}, 0 ≤ r → ∀ x y, Bohr U r y →
    |Real.log (w (x+y)) - Real.log (w x)| ≤ 2^L * r
  small : ∀ x y, Bohr U (eps L) y → |w (x+y) - w x| ≤ eps n * w x
  l1 : ∀ y, Bohr U (eps L) y → (𝔼 x, |w (x+y) - w x|) ≤ eps n
  high : ∀ ξ, InBox U n ξ → 1/2 ≤ (𝔼 y, (w y:ℂ) * chi ξ y).re

def Kernels : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ {n p d : ℕ} [NeZero p], 2 ≤ n → d ≤ 2^n →
    ∀ U : Fin d → ZMod p, ∃ w, Kernel U n (C*n) w

end Cyclic.Orders.NearFour.Exact
end
