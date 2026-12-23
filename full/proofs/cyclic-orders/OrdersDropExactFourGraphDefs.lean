import OrdersDropExactFourDefs
import OrdersFibreExactFourDefs

noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Finset U3Network Denom.Exact
open Cube (len pr)
open Sharp (eps)
open scoped Classical Pointwise BigOperators
set_option autoImplicit false

def Coordinates {p : ℕ} [NeZero p] (n k : ℕ) (D : ZMod p → Prop) (u : ZMod p → ℝ) :=
  ∃ S : ZMod p → Prop, (∀ x, S x → D x) ∧ eps n ≤ pr S ∧
    ∃ r ≤ k, ∃ (a : Fin r → ZMod p) (b : Fin r → ℝ) (c : ℝ) (m : ZMod p → Fin r → ℤ),
      (∀ x i, (m x i).natAbs ≤ 2^n) ∧ ∀ x, S x →
        u x = c + ∑ i, b i * (center (a i*x) + m x i)

def GraphCoordinates : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 2 ≤ n →
    ∀ {p : ℕ} [Fact (Nat.Prime p)] {d : ℕ}, d ≤ A*n^2 →
      ∀ (D : ZMod p → Prop) (u : ZMod p → ZMod p) (P : Fin d → ZMod p),
        eps (A*n) ≤ pr D → GraphCover (A*n) D u P →
        Coordinates (C*n) (C*(n+d)) D (fun x => (u x).val)

def IntegerGraphCoordinates : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 2 ≤ n →
    ∀ {p : ℕ} [Fact (Nat.Prime p)] {d : ℕ}, d ≤ A*n^2 →
      ∀ (D : ZMod p → Prop) (u : ZMod p → ℤ) (P : Fin d → ℤ),
        eps (A*n) ≤ pr D → GraphCover (A*n) D u P →
        Coordinates (C*n) (C*(n+d)) D (fun x => u x)

end Cyclic.Orders.NearFour.Exact
end
