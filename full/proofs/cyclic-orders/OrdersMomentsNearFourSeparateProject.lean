import OrdersMomentsNearFourSeparateGap

/-! Keep the original target group by subtracting a retraction instead
of passing to a quotient. The active Euclidean subspace is orthogonal
to the removed directions, so unit errors stay unit errors. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Metric
open Module Finset
open scoped Classical BigOperators
set_option autoImplicit false

namespace Separate

open Submodule
open scoped RealInnerProductSpace
variable {E G I : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [AddCommGroup G] {π : E →+ G} {R : ℝ}

def reducedMap (π : E →+ G) (W : Submodule ℝ E) (L : G →+ G) : Wᗮ →+ G :=
  L.comp (π.comp Wᗮ.subtype.toAddMonoidHom)

theorem project (π : E →+ G) (hR : 0 ≤ R) :
    ∃ (W : Submodule ℝ E) (L : G →+ G),
      Far (reducedMap π W L) R ∧
      (∀ x, Close π 1 x → Close (reducedMap π W L) 1 (L x)) ∧
      ∀ x y, Close (reducedMap π W L) R (L x - y) →
        Close π (R + (finrank ℝ E:ℝ) * R) (x-y) := by
  obtain ⟨W,hW,hfar⟩ := gap π hR
  obtain ⟨L,hL,hcover⟩ := retract π W
  refine ⟨W,L,?_,?_,?_⟩
  · intro z hz hd
    obtain ⟨w,hw,he⟩ := (hL (π z.val)).mp hz
    have h₁ : π (z.val - w) = 0 := by rw [map_sub,he,sub_self]
    have h₂ : ‖z.val - w - -w‖ ≤ R := by rw [sub_neg_eq_add,sub_add_cancel]; exact hd
    have h₃ := hfar _ h₁ _ (W.neg_mem hw) h₂
    have h₄ : z.val ∈ W := by simpa using W.add_mem h₃ hw
    have h₅ : inner ℝ z.val z.val = 0 := (W.mem_orthogonal _).mp z.property _ h₄
    exact Subtype.ext (inner_self_eq_zero.mp h₅)
  · rintro _ ⟨v,hv,rfl⟩
    let z := Wᗮ.orthogonalProjectionOnto v
    refine ⟨z,(Wᗮ.norm_orthogonalProjectionOnto_apply_le v).trans hv,?_⟩
    have h : v - z.val ∈ W := by
      have h₁ := sub_starProjection_mem_orthogonal (K := Wᗮ) v
      rw [orthogonal_orthogonal,starProjection_apply] at h₁
      exact h₁
    have he := (hL (π (v - z.val))).mpr ⟨_,h,rfl⟩
    rw [map_sub,map_sub,sub_eq_zero] at he
    exact he.symm
  · rintro x y ⟨z,hz,he⟩
    change L (π z.val) = L x - y at he
    obtain ⟨w,hw,hw'⟩ := hcover (x - π z.val)
    have h₁ : Close π R (π z.val) := ⟨z.val,hz,rfl⟩
    have h₂ := (hW _ hw).mono
      (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr W.finrank_le) hR)
    have h₃ : π z.val + π w = x - y := by rw [hw',map_sub,he]; abel
    exact h₃ ▸ h₁.add h₂

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
lemma good_down [AddCommGroup I] {F : Type} [NormedAddCommGroup F]
    {τ : F →+ G} {L : G →+ G} (h : ∀ x, Close π 1 x → Close τ 1 (L x))
    {S : I → Prop} {f : I → G} {q : I × I × I} (hg : Good π S f q) :
    Good τ S (L ∘ f) q := by
  refine ⟨hg.1,?_⟩
  simpa only [Slope.alt4,map_sub,map_add,Function.comp_apply] using h _ hg.2

#print axioms project
end Separate
end Cyclic.Orders.NearFour.Metric
end
