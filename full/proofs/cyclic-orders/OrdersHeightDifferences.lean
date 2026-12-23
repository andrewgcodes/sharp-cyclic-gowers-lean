import OrdersHeightFiber

/-! Pass to the smaller subgroup only after subtracting
the reference completion. The same subtraction makes the
retained differences distinct in the desired block. -/
noncomputable section
namespace Cyclic.Orders.Joint.Height
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {α β V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup W] [Module ℝ W] {D : Finset α} {L : ℝ}


theorem completion_differences (hd : D.Nonempty)
    {Γ : AddSubgroup V} {π : V →ₗ[ℝ] W} {U : Submodule ℝ W} {R : V →ₗ[ℝ] ℝ}
    (F : α → V) (tag : α → β) (C : β → W) (u : α → W)
    (hmem : ∀ x ∈ D, F x ∈ Γ) (hsize : ∀ x ∈ D, ‖F x‖ ≤ L)
    (hread : ∀ x ∈ D, R (F x) = 0)
    (hπ : ∀ x ∈ D, π (F x) = C (tag x) + u x)
    (hu : ∀ x ∈ D, u x ∈ U) (hi : Set.InjOn u (D : Set α)) :
    ∃ a ∈ D, ∃ S : Finset α, S ⊆ D ∧ a ∈ S ∧
      D.card ≤ (D.image tag).card * S.card ∧
      Set.InjOn (fun x => F x - F a) (S : Set α) ∧
      ∀ x ∈ S, F x - F a ∈ restricted Γ π U R ∧
        π (F x - F a) = u x - u a ∧ ‖F x - F a‖ ≤ 2*L := by
  obtain ⟨a,ha,S,hS,haS,hcard,ht⟩ := freeze hd tag
  have hdif (x) (hx : x ∈ S) :
      F x - F a ∈ restricted Γ π U R ∧ π (F x - F a) = u x - u a := by
    have h₁ := hπ x (hS hx)
    rw [ht x hx] at h₁
    exact subtract_original (hmem x (hS hx)) (hmem a ha)
      ((hread x (hS hx)).trans (hread a ha).symm) h₁ (hπ a ha) (hu x (hS hx)) (hu a ha)
  refine ⟨a,ha,S,hS,haS,hcard,?_,fun x hx => ⟨(hdif x hx).1,(hdif x hx).2,?_⟩⟩
  · intro x hx y hy he
    have hh := congrArg π he
    change π (F x - F a) = π (F y - F a) at hh
    rw [(hdif x hx).2,(hdif y hy).2] at hh
    exact hi (hS hx) (hS hy) (sub_left_inj.mp hh)
  rw [two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hsize x (hS hx)) (hsize a ha))

#print axioms completion_differences

end Cyclic.Orders.Joint.Height
end
