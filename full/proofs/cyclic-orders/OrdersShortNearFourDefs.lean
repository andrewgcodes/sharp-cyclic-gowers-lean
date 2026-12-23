import OrdersNearFourDefs
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.Algebra.BigOperators.Fin

noncomputable section
namespace Cyclic.Orders.NearFour
open Module Finset
open scoped Classical BigOperators
set_option autoImplicit false

def Reduced : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {r : ℕ} (Λ : Submodule ℤ E), (∀ R : ℝ, {x : E | x ∈ Λ ∧ ‖x‖ ≤ R}.Finite) →
    finrank ℝ (Submodule.span ℝ (Λ : Set E)) = r →
    ∃ (β : Fin r → E) (dual : E →ₗ[ℝ] Vec r),
      (∀ i, β i ∈ Λ) ∧ (∀ x ∈ Λ, ∀ i, ∃ m : ℤ, dual x i = (m:ℝ)) ∧
      (∀ x ∈ Submodule.span ℝ (Λ : Set E), x = ∑ i, dual x i • β i) ∧
      (∀ i, 0 < ‖β i‖) ∧ (∀ i x, |dual x i| * ‖β i‖ ≤ (2:ℝ)^(3*r) * ‖x‖) ∧
      (∀ i j, dual (β j) i = if i = j then 1 else 0)

def DualWidths : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ {ι : Type} [Fintype ι] (Λ : Submodule ℤ (ι → ℤ)) (R : ℝ), 0 < R →
    Submodule.span ℤ {x : ι → ℤ | x ∈ Λ ∧ ∀ i, |(x i:ℝ)| ≤ R} = Λ →
    let r := finrank ℤ Λ
    ∃ (f : Λ →ₗ[ℤ] (Fin r → ℤ)) (w : Fin r → ℕ), Function.Injective f ∧
      (∏ i, (1+w i)) ≤ (C*(r+1))^(C*r) *
        Set.ncard {x : ι → ℤ | x ∈ Λ ∧ ∀ i, |(x i:ℝ)| ≤ R} ∧
      ∀ x : Λ, (∀ i, |(x.val i:ℝ)| ≤ R) → ∀ i, (f x i).natAbs ≤ w i

end Cyclic.Orders.NearFour
end
