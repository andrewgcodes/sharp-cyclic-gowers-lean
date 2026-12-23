import OrdersNearFourDefs
import DenomExactBox

/-! A single finite noise for independently tested arithmetic boxes.
All costs are in natural logarithms. -/

noncomputable section
namespace Cyclic.Orders.NearFour
open Finset Denom.Exact
open scoped Classical BigOperators
set_option autoImplicit false
variable {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I]

def convPow (Z : Law G) : ℕ → Law G
  | 0 => Law.pure 0
  | m+1 => (convPow Z m).conv Z

def Capacity (b : ℕ) : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∃ C : ℕ, 1 ≤ C ∧ ∀ t : ℕ, 2 ≤ t →
    let n := t^b
    ∀ {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I] [Nonempty I] {d d₀ : ℕ},
    d ≤ A*n → d₀ ≤ A*n*t → ∀ (P : I → Fin d → G) (W : Fin d₀ → G),
    ∃ (Z : Law G) (S : Finset G),
      (∀ m : ℕ, 1 ≤ m → m ≤ 2^n → (convPow Z m).H ≤ ↑(C*n*(1+d₀+d*t))) ∧
      (∀ v ∈ S, ∀ j : ℕ, j ≤ 2^n → (∑ x, |Z.mass (x+j•v)-Z.mass x|) ≤ 1/3) ∧
      99/100 ≤ Cube.pr (fun a : Fin (1+8*b) → I => ∀ v, (∀ i, ∃ x y,
        IBox (A*n) (P (a i)) x ∧ IBox (A*n) W y ∧ x+y=v) → v ∈ S)

end Cyclic.Orders.NearFour
end
