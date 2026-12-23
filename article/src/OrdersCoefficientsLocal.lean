import OrdersCoefficientsTable
import OrdersCoefficientsProject

/-! Pairwise output of the three-list argument, before and after
subtracting the ordered error tags. -/
noncomputable section
namespace Cyclic.Orders.Coefficients
open Finset Sharp Denom.Exact Ordered
open scoped Classical BigOperators
set_option autoImplicit false
variable {V : Type} [AddCommGroup V] [Module ℚ V] {d j k : ℕ}

def Good (B : Balls V) (t L : ℕ) (P : Fin j → V) (u K : ℕ) (W : Fin k → V)
    (M₁ M₂ M₃ : (Fin d → ℚ) →ₗ[ℚ] V) :=
  ∀ a b c, Short.SmallVec (2^L) a → Short.SmallVec (2^L) b → Short.SmallVec (2^L) c →
    Thick B t (RBox L P) (M₁ a + M₂ b - M₃ c) → Thick B u (RBox K W) (M₁ a)

def LocalPairAt (C : ℕ) : Prop :=
  ∀ {L d e j k t u K : ℕ}, 2 ≤ L → d ≤ L → e ≤ L →
    ∀ {V I : Type} [AddCommGroup V] [Module ℚ V] (B : Balls V), Short.Lift.Stable B →
    ∀ (A : Finset V) (P : Fin j → V) (W : Fin k → V)
      (M₁ M₂ M₃ : (Fin d → ℚ) →ₗ[ℚ] V) (N : (Fin e → ℚ) →ₗ[ℚ] V),
      Columns L A M₁ → ∀ (X Y Z : I → Fin d → ℚ) (T : I → Fin e → ℚ),
      (∀ i, Short.SmallVec (2^L) (X i)) → (∀ i, Short.SmallVec (2^L) (Y i)) →
      (∀ i, Short.SmallVec (2^L) (Z i)) → (∀ i, Short.SmallVec (2^L) (T i)) →
      (∀ i, Thick B t (RBox L P) (M₁ (X i) + M₂ (Y i) - M₃ (Z i) - N (T i))) →
      Good B (L^C*t) (L^C) P u K W M₁ M₂ M₃ →
      ∃ M : (Fin e → ℚ) →ₗ[ℚ] V, Columns (L^C) A M ∧
        ∀ i, Thick B u (RBox K W) (M₁ (X i) - M (T i))

def PairAt (m r C : ℕ) : Prop :=
  ∀ {n L d e j k t u K : ℕ}, 2 ≤ n → n ≤ L → d ≤ L → e ≤ L →
    ∀ {H V : Type} [AddCommGroup H] [AddCommGroup V] [Module ℚ V]
      (B : Balls V), Short.Lift.Stable B →
    ∀ (A : Finset V) (P : Fin j → V) (W : Fin k → V)
      (M₁ M₂ M₃ : (Fin d → ℚ) →ₗ[ℚ] V) (N : (Fin e → ℚ) →ₗ[ℚ] V),
      Columns L A M₁ → ∀ (X Y Z : Tab m r H (Fin d → ℚ)) (T : Tab m r H (Fin e → ℚ)),
      (∀ p x z, Short.SmallVec (2^L) (X p x z)) → (∀ p x z, Short.SmallVec (2^L) (Y p x z)) →
      (∀ p x z, Short.SmallVec (2^L) (Z p x z)) → (∀ p x z, Short.SmallVec (2^L) (T p x z)) →
      Err m r n (Thick B t (RBox L P))
        (fun p x z => M₁ (X p x z) + M₂ (Y p x z) - M₃ (Z p x z) - N (T p x z)) →
      Good B (L^C*t) (L^C) P u K W M₁ M₂ M₃ →
      ∃ M : (Fin e → ℚ) →ₗ[ℚ] V, Columns (L^C) A M ∧
        Err m r (C*n) (Thick B u (RBox K W)) (fun p x z => M₁ (X p x z) - M (T p x z))

end Cyclic.Orders.Coefficients
end
