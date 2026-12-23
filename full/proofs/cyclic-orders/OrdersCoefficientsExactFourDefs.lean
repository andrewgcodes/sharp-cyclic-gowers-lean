import OrdersFibreExactFourKernelDefs
import OrdersDropExactFourGraphDefs
import OrdersOrderedGraph
import GowersSlots

/-! The row frequencies are selected once, before the test kernel or
any further restriction of their domain is chosen. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Finset Gowers
open Sharp (eps)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p : ℕ} [NeZero p]

def RowMass (n : ℕ) (D : ZMod p → Prop) (f : ZMod p → ℂ)
    (ξ : ZMod p → ZMod p) (P : Finset (ZMod p)) :=
  ∀ a, D a → eps n ≤ ∑ h ∈ P, ‖hat (delta a f) (ξ a+h)‖^2

def rowTest (f : ZMod p → ℂ) (a t : ZMod p) : ℂ :=
  conj (𝔼 x, delta a (delta t f) x)

def RelativeGraph : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 2 ≤ n →
    ∀ {p : ℕ} [Fact (Nat.Prime p)] {d : ℕ}, d ≤ A*n^2 →
    ∀ (f : ZMod p → ℂ) (U : Fin d → ZMod p) (P : Finset (ZMod p)),
      Bdd f → (∀ h ∈ P, InBox U (A*n) h) →
      eps (A*n) ≤ 𝔼 a, 𝔼 b, ∑ h ∈ P, ‖hat (delta a (delta b f)) h‖^2 →
      ∃ (D : ZMod p → Prop) (ξ : ZMod p → ZMod p), eps (C*n) ≤ Cube.pr D ∧
        RowMass (C*n) D f ξ P ∧ GraphCover (C*n) D ξ U

end Cyclic.Orders.NearFour.Exact
end
