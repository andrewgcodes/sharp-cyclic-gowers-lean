import OrdersNetworkNearFourDefs
import U3ShortDefs

noncomputable section
namespace Cyclic.Orders.NearFour
open Finset Module Sharp Denom.Exact
open scoped Classical BigOperators
set_option autoImplicit false

def RealCapacity (b : ℕ) : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∃ C : ℕ, 1 ≤ C ∧ ∀ t : ℕ, 2 ≤ t →
    ∀ {I : Type} [Fintype I] [Nonempty I] {d d₀ : ℕ}, d ≤ A*t^b → d₀ ≤ A*t^(b+1) →
    ∀ (P : I → Fin d → ℝ) (W : Fin d₀ → ℝ),
    ∃ (k : ℕ) (U : Fin k → ℝ), k ≤ C*t^(b+1) ∧
      9/10 ≤ Cube.pr (fun j : Fin (1+8*b) → I => ∀ v, (∀ i, ∃ x y,
        IBox (A*t^b) (P (j i)) x ∧ IBox (A*t^b) W y ∧ v = x+y) → IBox (C*t^b) U v)

def SharpCapacity (b : ℕ) : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∃ C : ℕ, 1 ≤ C ∧ ∀ t : ℕ, 2 ≤ t →
    ∀ {I : Type} [Fintype I] [Nonempty I] {d d₀ : ℕ}, d ≤ A*t^b → d₀ ≤ A*t^b*t →
    ∀ (P : I → Fin d → ℝ) (W : Fin d₀ → ℝ),
    ∃ (k : ℕ) (U : Fin k → ℝ), k ≤ C*(1+d₀+d*t) ∧
      99/100 ≤ Cube.pr (fun j : Fin (1+8*b) → I => ∀ v, (∀ i, ∃ x y,
        IBox (A*t^b) (P (j i)) x ∧ IBox (A*t^b) W y ∧ x+y=v) → IBox (C*t^b) U v)

end Cyclic.Orders.NearFour
end
