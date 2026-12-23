import OrdersDenomMixedMean

/-! Mixed finite graphs for every number of directions, including zero.
Haar orthogonality extracts exact cubes, so the sparse rational rank
statement applies directly to the labels. -/

noncomputable section
namespace Cyclic.Orders
open Sharp Finset
open scoped Classical
set_option autoImplicit false

namespace Mixed

lemma rank_image {A : Type} [AddCommGroup A] [Fintype A] {t N : ℕ}
    (γ : A → Z t) (S : A → Prop) (h : On (rat ∘ γ) S N) :
    rank ((univ.filter S).image γ) ≤ N := by
  obtain ⟨W,hf,hw,hm⟩ := h
  refine le_trans (Submodule.finrank_mono (t := W) ?_) hw
  apply Submodule.span_le.mpr
  rintro _ ⟨k,hk,rfl⟩
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hk
  exact hm x (mem_filter.mp hx).2

lemma loss_pos (J : ℕ) : 1 ≤ loss J := by
  unfold loss
  exact Nat.one_le_of_lt (by positivity)

end Mixed

theorem mixed_finite (J : ℕ) (h : Sparse (J+1)) : MixedFinite J := by
  obtain ⟨c,hc,h⟩ := h
  let u := Mixed.loss J
  let C := c*u^c
  have hu : 1 ≤ u := Mixed.loss_pos J
  have hcC : c ≤ C := Nat.le_mul_of_pos_right c (by positivity)
  have huC : c*u ≤ C := Nat.mul_le_mul_left c (Nat.le_self_pow (by omega) _)
  refine ⟨C,hc.trans hcC,?_⟩
  intro H _ _ n t hn E γ ψ F hψ hF hm he
  have hn' : 2 ≤ u*n := hn.trans (Nat.le_mul_of_pos_left n hu)
  obtain ⟨S,hE,hS,hq⟩ := h hn' E (rat ∘ γ)
    (Mixed.exact_cubes J E γ ψ F hψ hF hm he)
  refine ⟨(univ.filter S).image γ,(Mixed.rank_image γ S hq).trans ?_,?_⟩
  · rw [mul_pow,← mul_assoc]
    exact Nat.mul_le_mul_left C (Nat.pow_le_pow_right (by omega) hcC)
  · have hε : eps (C*n) ≤ eps (c*(u*n)) := by
      apply div_le_div_of_nonneg_left zero_le_one (by positivity)
      apply pow_le_pow_right₀ (by norm_num)
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ huC
    refine hε.trans (hS.trans (Cube.pr_mono fun a ha => ?_))
    exact ⟨hE a ha,mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ a,ha⟩)⟩

#print axioms mixed_finite
end Cyclic.Orders
end
