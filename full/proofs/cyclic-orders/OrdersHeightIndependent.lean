import OrdersHeightDifferences

/-! Give each discrepancy direction its own set of
completions. Independent projected directions distinguish
the sums, even when the completion sets are disjoint. -/
noncomputable section
namespace Cyclic.Orders.Joint.Height
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {α β V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup W] [Module ℝ W] {D : Finset α} {L : ℝ}
variable {I Y : Type} [Fintype I] [AddCommGroup Y] [Module ℝ Y]


theorem independent_sums (S : I → Finset α) (F : I → α → V) (u : I → α → ℝ)
    (π : V →ₗ[ℝ] Y) {d : I → Y} (hd : LinearIndependent ℝ d)
    (hu : ∀ i, Set.InjOn (u i) (S i : Set α))
    (he : ∀ i, ∀ x ∈ S i, π (F i x) = u i x • d i) :
    Function.Injective (fun z : ∀ i, ↥(S i) => ∑ i, F i (z i).val) := by
  intro x y h
  have hh := congrArg π h
  change π (∑ i, F i (x i).val) = π (∑ i, F i (y i).val) at hh
  rw [map_sum,map_sum] at hh
  have hs : ∑ i, (u i (x i).val - u i (y i).val) • d i = 0 := by
    simp only [sub_smul,sum_sub_distrib,sub_eq_zero]
    exact (sum_congr rfl fun i _ => (he i _ (x i).property).symm).trans
      (hh.trans (sum_congr rfl fun i _ => he i _ (y i).property))
  have hz := Fintype.linearIndependent_iff.mp hd _ hs
  exact funext fun i => Subtype.ext (hu i (x i).property (y i).property
    (sub_eq_zero.mp (hz i)))

omit [NormedSpace ℝ V] in
theorem count_sums (S : I → Finset α) (F : I → α → V) (Γ : AddSubgroup V)
    (hi : Function.Injective (fun z : ∀ i, ↥(S i) => ∑ i, F i (z i).val))
    (hF : ∀ i, ∀ x ∈ S i, F i x ∈ Γ ∧ ‖F i x‖ ≤ L) :
    ∃ T : Finset V, T.card = ∏ i, (S i).card ∧
      ∀ v ∈ T, v ∈ Γ ∧ ‖v‖ ≤ Fintype.card I * L := by
  let total := fun z : ∀ i, ↥(S i) => ∑ i, F i (z i).val
  refine ⟨univ.image total,?_,?_⟩
  · rw [card_image_of_injective _ hi,card_univ]
    simp only [Fintype.card_pi,Fintype.card_coe]
  intro v hv
  obtain ⟨z,_,rfl⟩ := mem_image.mp hv
  have hh (i : I) := hF i _ (z i).property
  refine ⟨Γ.sum_mem (fun i _ => (hh i).1),?_⟩
  refine (norm_sum_le _ _).trans ((sum_le_sum (s:=univ) (fun i _ => (hh i).2)).trans_eq ?_)
  rw [sum_const,card_univ,nsmul_eq_mul]

#print axioms independent_sums
#print axioms count_sums

end Cyclic.Orders.Joint.Height
end
