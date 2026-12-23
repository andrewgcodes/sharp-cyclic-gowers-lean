import OrdersHeightSpan

/-! Freeze the unwanted mixed coordinates on the original
completions. The retained set contains the reference point
used to take differences. -/
noncomputable section
namespace Cyclic.Orders.Joint.Height
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {α β V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup W] [Module ℝ W] {D : Finset α} {L : ℝ}


theorem freeze (hd : D.Nonempty) (tag : α → β) :
    ∃ a ∈ D, ∃ S : Finset α, S ⊆ D ∧ a ∈ S ∧
      D.card ≤ (D.image tag).card * S.card ∧ ∀ x ∈ S, tag x = tag a := by
  let members := fun t => D.filter (fun x => tag x = t)
  obtain ⟨t,ht,hmax⟩ := exists_max_image (D.image tag) (fun t => (members t).card)
    (hd.image tag)
  obtain ⟨a,ha,he⟩ := mem_image.mp ht
  refine ⟨a,ha,members t,filter_subset _ _,mem_filter.mpr ⟨ha,he⟩,?_,?_⟩
  · refine (card_eq_sum_card_image tag D).le.trans ?_
    refine (sum_le_sum (s:=D.image tag) (fun b hb => hmax b hb)).trans ?_
    rw [sum_const,smul_eq_mul]
  intro x hx
  exact (mem_filter.mp hx).2.trans he.symm

def restricted (Γ : AddSubgroup V) (π : V →ₗ[ℝ] W) (U : Submodule ℝ W)
    (R : V →ₗ[ℝ] ℝ) : AddSubgroup V :=
  Γ ⊓ (U.comap π).toAddSubgroup ⊓ (LinearMap.ker R).toAddSubgroup

theorem subtract_original {Γ : AddSubgroup V} {π : V →ₗ[ℝ] W} {U : Submodule ℝ W}
    {R : V →ₗ[ℝ] ℝ} {x y : V} {c u v : W}
    (hx : x ∈ Γ) (hy : y ∈ Γ) (hr : R x = R y)
    (h₁ : π x = c+u) (h₂ : π y = c+v) (hu : u ∈ U) (hv : v ∈ U) :
    x-y ∈ restricted Γ π U R ∧ π (x-y) = u-v := by
  have he : π (x-y) = u-v := by rw [map_sub,h₁,h₂,add_sub_add_left_eq_sub]
  refine ⟨⟨⟨Γ.sub_mem hx hy,?_⟩,?_⟩,he⟩
  · change π (x-y) ∈ U
    rw [he]
    exact U.sub_mem hu hv
  change R (x-y) = 0
  rw [map_sub,hr,sub_self]

#print axioms freeze
#print axioms subtract_original

end Cyclic.Orders.Joint.Height
end
