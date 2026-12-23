import OrdersCoefficientsNearFourPhase

/-! Two geometric inputs. Neither requires a full-rank period lattice. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Metric
open Module
open scoped Classical
set_option autoImplicit false

def Far {E G : Type} [NormedAddCommGroup E] [AddCommGroup G]
    (π : E →+ G) (R : ℝ) := ∀ z, π z = 0 → ‖z‖ ≤ R → z = 0

def Rounding : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 2 ≤ n →
    ∀ {E G I : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [AddCommGroup G] [Fintype I],
    (finrank ℝ E)^2 ≤ A*n → ∀ (π : E →+ G), Far π 1 →
    ∀ (f : I → G) (R : I → I → I → I → Prop),
      (∀ a b c d, R a b c d → Close π 16 (f a - f b - (f c - f d))) →
      ∃ (g : I → G) (T : Finset G), (∀ x, Close π ((2:ℝ)^(C*n)) (f x - g x)) ∧
        T.card ≤ 2^(C*n) ∧ ∀ a b c d, R a b c d → g a - g b - (g c - g d) ∈ T

def Transference : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (Λ : AddSubgroup E) (R : ℝ), 0 < R →
      (∀ z ∈ Λ, ‖z‖ ≤ R → z = 0) →
      ∀ x : E, ∃ y : E, (∀ z ∈ Λ, ∃ a : ℤ, inner ℝ y z = a) ∧
        ‖x-y‖ ≤ ((finrank ℝ E:ℝ)+2)^C/R

end Cyclic.Orders.NearFour.Metric
end
