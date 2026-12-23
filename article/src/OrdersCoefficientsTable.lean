import OrdersCoefficientsInterfaces
import OrdersCoefficientsReduction
import OrdersCoefficientsUses

/-! Quantifiers for the split induction. Every comparison is relative
to a single finite alphabet shared by the slices and their readouts. -/
noncomputable section
namespace Cyclic.Orders.Coefficients
open Finset Sharp Denom.Exact Ordered
open scoped Classical BigOperators
set_option autoImplicit false

def TableAt (m r c : ℕ) : Prop :=
  ∀ {n L t d : ℕ}, 2 ≤ n → n ≤ L → d ≤ L →
    ∀ {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]
      (B : Balls V), Short.Lift.Stable B → ∀ (A : Finset V) (F : Tab m r H V) (P : Fin d → V),
      A.card ≤ 2^L → (∀ p x z, F p x z ∈ A) → (∀ i, P i ∈ A) →
      Table m r n L (Thick B t (RBox L P)) F →
      ∃ (e : ℕ) (W : Fin e → V), e ≤ L^c ∧ (∀ i, Uses (L^c) A (W i)) ∧
        Err m r (c*n) (Thick B (L^c*t) (RBox (L^c) W)) F

def TableReturn (m r : ℕ) := ∃ c : ℕ, 1 ≤ c ∧ TableAt m r c

def CommonAt (m r c : ℕ) : Prop :=
  ∀ {n L t d : ℕ}, 2 ≤ n → n ≤ L → d ≤ L →
    ∀ {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]
      (B : Balls V), Short.Lift.Stable B → ∀ (A : Finset V) (F : Tab (m+1) r H V) (P : Fin d → V),
      A.card ≤ 2^L → (∀ p x z, F p x z ∈ A) → (∀ i, P i ∈ A) →
      Table (m+1) r n L (Thick B t (RBox L P)) F →
      ∃ (e j : ℕ) (W : Fin e → V) (T : Tab m r H (Fin j → ℚ))
        (S : H → Prop) (M : H → (Fin j → ℚ) →ₗ[ℚ] V),
        Eq5 B A (L^c*t) (c*n) (L^c) (slice F) W T S M

def ShiftAt (m r c : ℕ) : Prop :=
  ∀ {n L t d e j : ℕ}, 2 ≤ n → n ≤ L → d ≤ L →
    ∀ {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]
      (B : Balls V), Short.Lift.Stable B → ∀ (A : Finset V) (F : Tab (m+1) r H V) (P : Fin d → V),
      A.card ≤ 2^L → (∀ p x z, F p x z ∈ A) → (∀ i, P i ∈ A) →
      Table (m+1) r n L (Thick B t (RBox L P)) F →
      ∀ {W : Fin e → V} {T : Tab m r H (Fin j → ℚ)} {S : H → Prop}
        {M : H → (Fin j → ℚ) →ₗ[ℚ] V}, Eq9 B A t n L (slice F) W T S M →
      ∃ (e' : ℕ) (W' : Fin e' → V), e' ≤ L^c ∧ (∀ i, Uses (L^c) A (W' i)) ∧
        Err (m+1) r (c*n) (Thick B (L^c*t) (RBox (L^c) W')) F

end Cyclic.Orders.Coefficients
end
