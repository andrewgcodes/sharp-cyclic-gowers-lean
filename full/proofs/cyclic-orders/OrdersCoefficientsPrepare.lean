import OrdersCoefficientsRoute

/-! Interfaces between projection of individual models and the selection
of one model shared on a positive fraction of the first inputs. -/
noncomputable section
namespace Cyclic.Orders.Coefficients
open Finset Sharp Denom.Exact Ordered
open scoped Classical BigOperators
set_option autoImplicit false

def LiftAt (m r c : ℕ) : Prop :=
  ∀ {n L t d : ℕ}, 2 ≤ n → n ≤ L → d ≤ L →
    ∀ {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]
      (B : Balls V), Short.Lift.Stable B → ∀ (A : Finset V) (F : Tab m r H V) (P : Fin d → V),
      A.card ≤ 2^L → (∀ p x z, F p x z ∈ A) → (∀ i, P i ∈ A) →
      Table m r n L (Thick B t (RBox L P)) F →
      Model m r (c*n) (L^c) B (L^c*t) A P F

def Prepared (m r n L : ℕ) {H V : Type} [AddCommGroup H] [AddCommGroup V] [Module ℚ V]
    {e : ℕ} (B : Balls V) (t : ℕ) (A : Finset V) (P : Fin e → V)
    (F : H → Tab m r H V) :=
  (∀ a, Model m r n L B t A P (F a)) ∧
  ∃ G : Ordered.Idx n → Tab m r H V, (∀ i, Model m r n L B t A P (G i)) ∧
    ∀ a b, ∃ i, Err m r n (Thick B t (RBox L P)) (F a + F b - F (a+b) - G i)

def PrepareAt (m r c : ℕ) : Prop :=
  ∀ {n L t d : ℕ}, 2 ≤ n → n ≤ L → d ≤ L →
    ∀ {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]
      (B : Balls V), Short.Lift.Stable B → ∀ (A : Finset V) (F : Tab (m+1) r H V) (P : Fin d → V),
      A.card ≤ 2^L → (∀ p x z, F p x z ∈ A) → (∀ i, P i ∈ A) →
      Table (m+1) r n L (Thick B t (RBox L P)) F →
      Prepared m r (c*n) (L^c) B (L^c*t) A P (slice F)

end Cyclic.Orders.Coefficients
end
