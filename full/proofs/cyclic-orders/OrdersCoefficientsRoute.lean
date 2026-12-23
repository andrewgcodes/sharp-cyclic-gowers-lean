import OrdersCoefficientsLocal

/-! Exact projection of the short coordinate constraints. The choice of
projection is made only after the bounds are fixed. -/
noncomputable section
namespace Cyclic.Orders.Coefficients
open Finset Sharp Denom.Exact Ordered
open scoped Classical BigOperators
set_option autoImplicit false

def ResolveAt (m r c : ℕ) : Prop :=
  ∀ {n L t d e : ℕ}, 2 ≤ n → n ≤ L → d ≤ L →
    ∀ {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]
      (B : Balls V), Short.Lift.Stable B →
    ∀ (P : Fin e → V) (F : Tab m r H V) (U : (Fin d → ℚ) →ₗ[ℚ] V)
      (T : Tab m r H (Fin d → ℚ)),
      Table m r n L (Thick B t (RBox L P)) F →
      (∀ p x z, Short.SmallVec (2^L) (T p x z)) →
      (∀ p x z, Thick B t (RBox L P) (F p x z - U (T p x z))) →
      ∀ π : (Fin d → ℚ) →ₗ[ℚ] (Fin d → ℚ),
      (∀ v, Short.SmallVec (2^(L^c)) v → Thick B (L^c*t) (RBox (L^c) P) (U v) → π v = 0) →
      Ordered.B m r (c*n) (fun p x z => π (T p x z)) ∧
        ∀ p, ShortX (L^c) (c*n) (fun x z => π (T p x z))

def Model (m r n L : ℕ) {H V : Type} [AddCommGroup H] [AddCommGroup V] [Module ℚ V]
    {e : ℕ} (B : Balls V) (t : ℕ) (A : Finset V) (P : Fin e → V)
    (F : Tab m r H V) :=
  ∃ (d : ℕ) (T : Tab m r H (Fin d → ℚ)) (M : (Fin d → ℚ) →ₗ[ℚ] V),
    d ≤ L ∧ Code m r n L T ∧ Columns L A M ∧
    Err m r n (Thick B t (RBox L P)) (F - fun p x z => M (T p x z))

end Cyclic.Orders.Coefficients
end
