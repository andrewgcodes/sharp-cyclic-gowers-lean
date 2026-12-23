import OrdersCoefficientsNearFourDefs

/-! A statement of the two entropy record estimates used by the
mixed metric lifting argument. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Metric
open Sharp (eps)
open Finset Balls
open scoped Classical BigOperators
set_option autoImplicit false

def Records : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 2 ≤ n →
    ∀ {I H V α : Type} [Fintype I] [Nonempty I] [AddCommGroup H] [Fintype H]
      [AddCommGroup V] [Fintype α] (B : Balls V) (π : V →+ H), B.reads π →
    ∀ (X : I → V), Function.Injective (π ∘ X) →
    ∀ (φ : I × I → α), B.precise X φ 1 →
    Fintype.card α ≤ 2^(A*n)*Fintype.card I → Fintype.card H ≤ 2^(A*n)*Fintype.card I →
    ∃ (μ : Law I) (S R : I → Prop) (j l t J : ℕ),
      eps (C*n) ≤ Cube.pr S ∧
      (∀ a b, S a → S b → B.moves (powerLaw μ (j+1)) (walk X (j+1))
        (X a-X b) t (1/1000000)) ∧
      3/4 ≤ μ.probability R ∧
      (∀ i, R i → μ.mass i ≤ (2:ℝ)^(C*n)/Fintype.card H) ∧
      t ≤ 2^(C*n) ∧ J^2 ≤ C*n^3 ∧ J+C*n+10 ≤ 2^l ∧
      ∃ (D : Tree I (j+1+l) → Prop) (Y : Type) (_ : Fintype Y) (f : Tree I (j+1+l) → Y),
        1/2 ≤ (powerLaw μ (j+1+l)).probability D ∧ Fintype.card Y ≤ Fintype.card H*2^J ∧
          ∀ a b, D a → D b → f a = f b → B.near t (walk X (j+1+l) a - walk X (j+1+l) b)

end Cyclic.Orders.NearFour.Metric
end
