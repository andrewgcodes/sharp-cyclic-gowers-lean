import OrdersShortNearFourDefs

/-! Uniform lattice coordinates under a fixed polynomial rank bound. -/
noncomputable section
namespace Cyclic.Orders.Flag
open Module
open scoped Classical BigOperators
set_option autoImplicit false

def Seysen (k : ℕ) : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∃ C : ℕ, 1 ≤ C ∧ ∀ t : ℕ, 2 ≤ t →
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {r : ℕ}, r ≤ A*t^k →
    ∀ (Λ : Submodule ℤ E), (∀ R : ℝ, {x : E | x ∈ Λ ∧ ‖x‖ ≤ R}.Finite) →
    finrank ℝ (Submodule.span ℝ (Λ : Set E)) = r →
    ∃ (β : Fin r → E) (dual : E →ₗ[ℝ] NearFour.Vec r),
      (∀ i, β i ∈ Λ) ∧ (∀ x ∈ Λ, ∀ i, ∃ m : ℤ, dual x i = (m:ℝ)) ∧
      (∀ x ∈ Submodule.span ℝ (Λ : Set E), x = ∑ i, dual x i • β i) ∧
      (∀ i, 0 < ‖β i‖) ∧ (∀ i x, |dual x i| * ‖β i‖ ≤ (2:ℝ)^(C*t^2) * ‖x‖) ∧
      (∀ i j, dual (β j) i = if i = j then 1 else 0)

end Cyclic.Orders.Flag
end
