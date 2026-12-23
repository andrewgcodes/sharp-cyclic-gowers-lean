import OrdersShortNearFourCell
import U3ShortCount

noncomputable section
namespace Cyclic.Orders.NearFour
open Module Finset
open scoped Classical BigOperators
set_option autoImplicit false

namespace Width
open Matrix
open scoped Matrix


variable {r : ℕ} {A B : Mat r}

lemma total {N : ℕ} (h : mass A B ≤ 2^r * ((r+1)^r*N)) :
    (∏ i, (1+r*weight A (B.col i))) ≤ (2*(r+1))^(2*r)*N := by
  calc
    _ ≤ ∏ i, (r+1)*weight A (B.col i) := by
      apply prod_le_prod'
      intro i _
      rw [add_mul,one_mul,add_comm 1]
      exact Nat.add_le_add_left (le_max_left _ _) _
    _ = (r+1)^r*mass A B := by rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin];rfl
    _ ≤ _ := Nat.mul_le_mul_left _ h
    _ = 2^r * ((r+1)^(2*r)*N) := by rw [two_mul,pow_add];ring
    _ ≤ _ := by
      rw [mul_pow,mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))

theorem on_box {ι : Type} (P : Z r →ₗ[ℤ] (ι → ℤ)) {R : ℝ} (hR : 0 < R)
    (hf : (points P R).Finite) (hs : Submodule.span ℤ (points P R) = ⊤) :
    ∃ (f : Z r →ₗ[ℤ] Z r) (w : Fin r → ℕ), Function.Injective f ∧
      (∏ i, (1+w i)) ≤ (2*(r+1))^(2*r)*(points P R).ncard ∧
      ∀ x ∈ points P R, ∀ i, (f x i).natAbs ≤ w i := by
  have h₀ : 0 ∈ points P R := fun i => by simp [hR.le]
  obtain ⟨A,ha,hm,he⟩ := largest hf hs h₀
  obtain ⟨B,hb⟩ := greedy Aᵀ
  have hM := mass_le (show Aᵀ.det ≠ 0 by rwa [det_transpose]) hb
  rw [det_transpose] at hM
  refine ⟨Bᵀ.mulVecLin,fun i => r*weight Aᵀ (B.col i),?_,?_,?_⟩
  · exact mulVec_injective_of_det_ne_zero (by rw [det_transpose]; exact hb.det)
  · exact total (hM.trans (Nat.mul_le_mul_left _ (determinant_bound hR ha hm hf)))
  · intro x hx i
    exact dual_eval ha (he x hx) (B.col i)

theorem widths_at {ι : Type} [Fintype ι] {Λ : Submodule ℤ (ι → ℤ)}
    (e : Λ ≃ₗ[ℤ] Z r) {R : ℝ} (hR : 0 < R)
    (hs : Submodule.span ℤ (U3.Short.box Λ R) = Λ) :
    ∃ (f : Λ →ₗ[ℤ] Z r) (w : Fin r → ℕ), Function.Injective f ∧
      (∏ i, (1+w i)) ≤ (2*(r+1))^(2*r)*(U3.Short.box Λ R).ncard ∧
      ∀ x : Λ, (∀ i, |(x.val i:ℝ)| ≤ R) → ∀ i, (f x i).natAbs ≤ w i := by
  let P := Λ.subtype.comp e.symm.toLinearMap
  have hi : Function.Injective P := Λ.subtype_injective.comp e.symm.injective
  have him : P '' points P R = U3.Short.box Λ R := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨(e.symm z).property,hz⟩
    · rintro ⟨hx,hs⟩
      have h : P (e ⟨x,hx⟩) = x := congrArg Subtype.val (e.symm_apply_apply _)
      exact ⟨_,by unfold points;rw [Set.mem_ofPred_eq,h];exact hs,h⟩
  have hfin : (points P R).Finite := by
    apply (U3.Short.box_finite Λ R).preimage hi.injOn |>.subset
    intro x hx
    exact him ▸ (show P x ∈ P '' points P R from Set.mem_image_of_mem _ hx)
  have hspan : Submodule.span ℤ (points P R) = ⊤ := by
    apply Submodule.map_injective_of_injective hi
    rw [Submodule.map_span,him,hs,Submodule.map_top]
    exact ((LinearMap.range_comp_of_range_eq_top Λ.subtype
      (LinearMap.range_eq_top.mpr e.symm.surjective)).trans (Submodule.range_subtype _)).symm
  obtain ⟨f,w,hf,hw,hc⟩ := on_box P hR hfin hspan
  refine ⟨f.comp e.toLinearMap,w,hf.comp e.injective,?_,?_⟩
  · rwa [← him,Set.ncard_image_of_injective _ hi]
  intro x hx i
  apply hc
  change ∀ j, |((e.symm (e x)).val j:ℝ)| ≤ R
  rwa [e.symm_apply_apply]

end Width

theorem dualWidths : DualWidths := by
  refine ⟨2,by decide,?_⟩
  intro ι inst Λ R hR hs
  exact Width.widths_at (finBasis ℤ Λ).equivFun hR hs

#print axioms dualWidths

end Cyclic.Orders.NearFour
end
