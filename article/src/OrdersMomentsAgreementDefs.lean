import OrdersAgreementDefs

/-! Common interface for the integral differences and the signed upper
moments passed to the weighted-circle and cover constructions. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Finset Cube Nil
open scoped Classical BigOperators
set_option autoImplicit false

variable {d k e L r : ℕ} {H : Type} [AddCommGroup H]

def Star (e : ℕ) (w : Word k → ℤ) (v : H → ℝ) (c : Params k H) :=
  ∀ R : Word k → ℝ, low (e+1) R →
    (∑ t, (w t : ℝ) * R t) = alt (fun t => v (slot t c) * R t)

def IntegralLift (r L : ℕ) (v : H → ℝ) :=
  (∀ x, |v x| ≤ (2:ℝ)^L) ∧ (0 < r → v 0 = 0) ∧
  ∀ c : Params r H, ∃ z : ℤ, alt (fun t => v (slot t c)) = (z:ℝ)

def TopData (k e L : ℕ) (F v : Fin d → H → ℝ) (w : Fin d → Params k H → Word k → ℤ) :=
  d ≤ L ∧ ∀ j, NP e L (F j) ∧ IntegralLift (k-e) L (v j) ∧
    ∀ c t, |w j c t| ≤ (2:ℤ)^L

def topValue (F : Fin d → H → ℝ) (w : Fin d → Params k H → Word k → ℤ)
    (c : Params k H) :=
  ∑ j, ∑ t, (w j c t : ℝ) * F j (slot t c)

lemma IntegralLift.mono {v : H → ℝ} {M : ℕ} (h : IntegralLift r L v) (hl : L ≤ M) :
    IntegralLift r M v :=
  ⟨fun x => (h.1 x).trans (pow_le_pow_right₀ (by norm_num) hl),h.2⟩

end Cyclic.Orders.Agreement
end
