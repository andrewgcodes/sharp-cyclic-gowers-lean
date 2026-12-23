import OrdersDropNearFour
import OrdersWalkBoundOne

/-! Allow a cubic private rank, a fourth power for the
shared list and a separate parameter for the rank enlargement.
The number of draws is fixed before the constants in the widths. -/
noncomputable section
namespace Cyclic.Orders.Joint.Wide
open Finset
open Denom.Exact (IBox)
open Cyclic.Orders.NearFour
open scoped Classical BigOperators
set_option autoImplicit false
variable {t b n A d d₀ : ℕ}

def Noise (b : ℕ) : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∃ C N : ℕ, 1 ≤ C ∧ ∀ {n t : ℕ}, N ≤ n → 2 ≤ t → t ≤ n → n ≤ t^b →
    ∀ {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I] [Nonempty I] {d d₀ : ℕ},
    d ≤ A*n^3 → d₀ ≤ A*n^4 → ∀ (P : I → Fin d → G) (W : Fin d₀ → G),
    ∃ (Z : Law G) (S : Finset G),
      (∀ m : ℕ, 1 ≤ m → m ≤ 2^n → (convPow Z m).H ≤ ↑(C*n*(1+d₀+d*t))) ∧
      (∀ v ∈ S, ∀ j : ℕ, j ≤ 2^n → (∑ x, |Z.mass (x+j•v)-Z.mass x|) ≤ 1/3) ∧
      99/100 ≤ Cube.pr (fun a : Fin (1+8*b) → I => ∀ v, (∀ i, ∃ x y,
        IBox (A*n) (P (a i)) x ∧ IBox (A*n) W y ∧ x+y=v) → v ∈ S)

def Intersection (b : ℕ) : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∃ C N : ℕ, 1 ≤ C ∧ ∀ {n t : ℕ}, N ≤ n → 2 ≤ t → t ≤ n → n ≤ t^b →
    ∀ {I : Type} [Fintype I] [Nonempty I] {d d₀ : ℕ}, d ≤ A*n^3 → d₀ ≤ A*n^4 →
    ∀ (P : I → Fin d → ℝ) (W : Fin d₀ → ℝ),
    ∃ (k : ℕ) (U : Fin k → ℝ), k ≤ C*(1+d₀+d*t) ∧
      99/100 ≤ Cube.pr (fun a : Fin (1+8*b) → I => ∀ v, (∀ i, ∃ x y,
        IBox (A*n) (P (a i)) x ∧ IBox (A*n) W y ∧ x+y=v) → IBox n U v)
end Cyclic.Orders.Joint.Wide
end
