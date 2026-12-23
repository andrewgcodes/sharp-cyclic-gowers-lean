import OrdersNearFourDefs

noncomputable section
namespace Cyclic.Orders.NearFour
open Sharp (eps)
open Finset
open Cube (len pr)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p n a c r s d : ℕ} {V G : Type}

def Quadruples [AddCommGroup G] (D : ZMod p → Prop) (q : ZMod p → G)
    (z : ZMod p × ZMod p × ZMod p) :=
  D z.1 ∧ D z.2.1 ∧ D z.2.2 ∧ D (z.1+z.2.1-z.2.2) ∧
  q z.1 + q z.2.1 = q z.2.2 + q (z.1+z.2.1-z.2.2)

def GraphLifts : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 2 ≤ n →
    ∀ {p : ℕ} [Fact (Nat.Prime p)] {V : Type} [AddCommGroup V] [Module ℝ V]
      (D : ZMod p → Prop) (q : ZMod p → V),
      eps (A*n) ≤ pr D → Freiman D q →
      ∃ S : ZMod p → Prop, (∀ x, S x → D x) ∧ eps (C*n) ≤ pr S ∧
        ∃ (r : ℕ) (Z : ZMod p → Vec r) (U : Vec r →ₗ[ℝ] V) (c : V),
          Lifts (C*n) Z ∧ ∀ x, S x → q x = c + U (Z x)

def TaggedLifts : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 2 ≤ n →
    ∀ {p : ℕ} [Fact (Nat.Prime p)] {V : Type} [AddCommGroup V] [Module ℝ V]
      (q : ZMod p → V), Regular (A*n) q →
      ∃ (r : ℕ) (Z : ZMod p → Vec r) (U : Vec r →ₗ[ℝ] V) (t : ZMod p → V),
        Lifts (C*n) Z ∧ (Cube.values t).card ≤ 2^(C*n) ∧ ∀ x, q x = U (Z x) + t x

def TorsionLifts : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 2 ≤ n →
    ∀ {p : ℕ} [Fact (Nat.Prime p)] {G V : Type} [AddCommGroup G]
      [AddCommGroup V] [Module ℝ V] (π : V →+ G), Function.Surjective π →
    ∀ (D : ZMod p → Prop) (q : ZMod p → G), eps (A*n) ≤ pr (Quadruples D q) →
      ∃ S : ZMod p → Prop, (∀ x, S x → D x) ∧ eps (C*n) ≤ pr S ∧
        ∃ (r D₀ : ℕ) (Z : ZMod p → Vec r) (U : Vec r →ₗ[ℝ] V) (c : V),
          1 ≤ D₀ ∧ D₀ ≤ 2^(C*n) ∧ Lifts (C*n) Z ∧
          ∀ x, S x → D₀ • q x = π (c + U (Z x))

end Cyclic.Orders.NearFour
end
