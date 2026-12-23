import OrdersAgreementDefs
import OrdersCoefficientsDefs
import OrdersCoefficientsMetric

noncomputable section
namespace Cyclic.Orders.Agreement
open Finset
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false


open Coefficients Denom.Exact

/-- The bit budget m may be much larger than the logarithm n of the
defect alphabet. The tag count depends on n alone. -/
def BoundedAlphabet (r : ℕ) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ {n m t : ℕ}, 2 ≤ n → n ≤ m →
    ∀ {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V],
    ∀ (B : Balls V), Short.Lift.Stable B →
    ∀ (D : Finset V), D.card ≤ 2^n →
    ∀ (f : (Fin r → H) → V), (Cube.values f).card ≤ 2^m →
    (∀ i : Fin r, ∀ x : Fin r → H, ∀ a b : H,
      ∃ z ∈ D, B.near t (Cube.defect (fun u => f (Function.update x i u)) a b - z)) →
    ∃ (P : Fin (m^C) → V) (T : (Fin r → H) → V),
      (∀ i, Uses (m^C) (Cube.values f ∪ D) (P i)) ∧
      (Cube.values T).card ≤ 2^(C*n) ∧
      (∀ x, Uses (m^C) (Cube.values f ∪ D) (T x)) ∧
      ∀ x, Thick B (m^C*t) (RBox (m^C) P) (f x - T x)

end Cyclic.Orders.Agreement
end
