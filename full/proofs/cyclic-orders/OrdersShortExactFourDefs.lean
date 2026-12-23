import OrdersShortNearFourDefs

noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Module Finset
open scoped Classical BigOperators
set_option autoImplicit false

def Seysen : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∃ C : ℕ, 1 ≤ C ∧ ∀ t : ℕ, 2 ≤ t →
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {r : ℕ}, r ≤ A*t^16 →
    ∀ (Λ : Submodule ℤ E), (∀ R : ℝ, {x : E | x ∈ Λ ∧ ‖x‖ ≤ R}.Finite) →
    finrank ℝ (Submodule.span ℝ (Λ : Set E)) = r →
    ∃ (β : Fin r → E) (dual : E →ₗ[ℝ] Vec r),
      (∀ i, β i ∈ Λ) ∧ (∀ x ∈ Λ, ∀ i, ∃ m : ℤ, dual x i = (m:ℝ)) ∧
      (∀ x ∈ Submodule.span ℝ (Λ : Set E), x = ∑ i, dual x i • β i) ∧
      (∀ i, 0 < ‖β i‖) ∧ (∀ i x, |dual x i| * ‖β i‖ ≤ (2:ℝ)^(C*t^8) * ‖x‖) ∧
      (∀ i j, dual (β j) i = if i = j then 1 else 0)

end Cyclic.Orders.NearFour.Exact
end
