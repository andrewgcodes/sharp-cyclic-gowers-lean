import OrdersHeightIndependent

/-! The count starts with the original completion sets.
Freezing incurs one factor per direction. Their translated
differences all land in the same restricted subgroup. -/
noncomputable section
namespace Cyclic.Orders.Joint.Height
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {α β V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup W] [Module ℝ W] {D : Finset α} {L : ℝ}
variable {I Y : Type} [Fintype I] [AddCommGroup Y] [Module ℝ Y]


theorem completion_product (D : I → Finset α) (hd : ∀ i, (D i).Nonempty)
    {Γ : AddSubgroup V} {π : V →ₗ[ℝ] W} {U : Submodule ℝ W} {R : V →ₗ[ℝ] ℝ}
    (F : I → α → V) (tag : I → α → β) (C : I → β → W) (u : I → α → W)
    (hmem : ∀ i, ∀ x ∈ D i, F i x ∈ Γ) (hsize : ∀ i, ∀ x ∈ D i, ‖F i x‖ ≤ L)
    (hread : ∀ i, ∀ x ∈ D i, R (F i x) = 0)
    (hπ : ∀ i, ∀ x ∈ D i, π (F i x) = C i (tag i x) + u i x)
    (hu : ∀ i, ∀ x ∈ D i, u i x ∈ U)
    (clock : W →ₗ[ℝ] Y) {d : I → Y} (hi : LinearIndependent ℝ d) (z : I → α → ℝ)
    (hz : ∀ i, Set.InjOn (z i) (D i : Set α))
    (he : ∀ i, ∀ x ∈ D i, clock (u i x) = z i x • d i) :
    ∃ T : Finset V, (∏ i, (D i).card) ≤ (∏ i, ((D i).image (tag i)).card) * T.card ∧
      ∀ v ∈ T, v ∈ restricted Γ π U R ∧ ‖v‖ ≤ Fintype.card I * (2*L) := by
  have hinj (i : I) : Set.InjOn (u i) (D i : Set α) := by
    intro x hx y hy hxy
    have hh := congrArg clock hxy
    rw [he i x hx,he i y hy] at hh
    exact hz i hx hy ((smul_left_injective ℝ (hi.ne_zero i)) hh)
  choose a ha S hS _haS hc _hI hgood using fun i =>
    completion_differences (hd i) (F i) (tag i) (C i) (u i) (hmem i) (hsize i)
      (hread i) (hπ i) (hu i) (hinj i)
  let g := fun i x => F i x - F i (a i)
  let c := fun i x => z i x - z i (a i)
  have hci (i : I) : Set.InjOn (c i) (S i : Set α) :=
    fun _ hx _ hy hh => hz i (hS i hx) (hS i hy) (sub_left_inj.mp hh)
  have he' (i : I) (x) (hx : x ∈ S i) :
      (clock.comp π) (g i x) = c i x • d i := by
    unfold g c
    rw [LinearMap.comp_apply,(hgood i x hx).2.1,map_sub,
      he i x (hS i hx),he i _ (ha i),← sub_smul]
  have ht := independent_sums S g c (clock.comp π) hi hci he'
  obtain ⟨T,hT,hT'⟩ := count_sums S g (restricted Γ π U R) ht
    (L:=2*L) fun i x hx => ⟨(hgood i x hx).1,(hgood i x hx).2.2⟩
  refine ⟨T,?_,hT'⟩
  rw [hT,← prod_mul_distrib]
  exact prod_le_prod' (fun i _ => hc i)

#print axioms completion_product

end Cyclic.Orders.Joint.Height
end
