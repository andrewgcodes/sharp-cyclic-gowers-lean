import OrdersShortNearFourLift

noncomputable section
namespace Cyclic.Orders.NearFour
open Module Finset
open scoped Classical BigOperators
set_option autoImplicit false

/-- In a full lattice the reconstruction and coordinate bounds hold
on the whole ambient space. -/
theorem reduced_full {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {r : ℕ} (Λ : Submodule ℤ E)
    (hfin : ∀ R : ℝ, {x : E | x ∈ Λ ∧ ‖x‖ ≤ R}.Finite)
    (hfull : Submodule.span ℝ (Λ : Set E) = ⊤) (hr : finrank ℝ E = r) :
    ∃ (β : Fin r → E) (dual : E →ₗ[ℝ] Vec r),
      (∀ i, β i ∈ Λ) ∧ (∀ x ∈ Λ, ∀ i, ∃ m : ℤ, dual x i = (m:ℝ)) ∧
      (∀ x, x = ∑ i, dual x i • β i) ∧
      (∀ i, 0 < ‖β i‖) ∧ (∀ i x, |dual x i| * ‖β i‖ ≤ (2:ℝ)^(3*r) * ‖x‖) ∧
      (∀ i j, dual (β j) i = if i = j then 1 else 0) := by
  have hr' : finrank ℝ (Submodule.span ℝ (Λ : Set E)) = r := by rw [hfull];simpa using hr
  obtain ⟨b,c,hb,hc,hx,hp,hb',hδ⟩ := reduced Λ hfin (r := r) hr'
  exact ⟨b,c,hb,hc,fun x => hx x (by rw [hfull];exact Submodule.mem_top),hp,hb',hδ⟩

#print axioms reduced
#print axioms reduced_full

end Cyclic.Orders.NearFour
end
