import OrdersCoefficientsNearFourPatch
import OrdersGowersNearFourBasis
import OrdersMomentsNearFourRound

/-! Subtract the part of each discrepancy visible to the spectral
band. The remaining pair differences are images of vectors in the
thin subspace of norm at most 16. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Metric
open Finset Module
open Sharp (eps)
open scoped Classical BigOperators RealInnerProductSpace
set_option autoImplicit false
variable {E G I Y : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [AddCommGroup G] {r L : ℕ}

namespace Correct

def residual (v : I → Y → ℝ) (i₀ : I) (u : Fin r → I) (c : I → Vec r) (i : I) : Y → ℝ :=
  v i - v i₀ - ∑ j, c i j • (v (u j)-v i₀)

omit [FiniteDimensional ℝ E] in
lemma in_range {M : E →ₗ[ℝ] (Y → ℝ)} {v : I → Y → ℝ} {i₀ i : I} {u : Fin r → I}
    {c : I → Vec r}
    (h : M.range.mkQ (v i) - M.range.mkQ (v i₀) =
      ∑ j, c i j • (M.range.mkQ (v (u j)) - M.range.mkQ (v i₀))) :
    residual v i₀ u c i ∈ M.range := by
  apply (Submodule.Quotient.mk_eq_zero _).mp
  change M.range.mkQ (residual v i₀ u c i) = 0
  simp only [residual,map_sub,map_sum,map_smul,h,sub_self]

lemma bound {v : I → Y → ℝ} {i₀ i : I} {u : Fin r → I} {c : I → Vec r}
    (hv : ∀ i y, |v i y| ≤ 1/100) (hc : ∀ j, |c i j| ≤ 1) (y : Y) :
    |residual v i₀ u c i y| ≤ (r:ℝ)+1 := by
  have hd (x) : |v x y - v i₀ y| ≤ 1 :=
    (abs_sub _ _).trans (by linarith only [hv x y,hv i₀ y])
  simp only [residual,Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  apply (abs_sub _ _).trans
  rw [add_comm (r:ℝ)]
  refine add_le_add (hd i) ((abs_sum_le_sum_abs _ _).trans ?_)
  apply (sum_le_sum (g := fun _ => (1:ℝ)) ?_).trans_eq (by simp)
  intro j _
  rw [abs_mul]
  exact mul_le_one₀ (hc j) (abs_nonneg _) (hd _)

lemma difference (v : I → Y → ℝ) (i₀ : I) (u : Fin r → I) (c : I → Vec r)
    {a b d e : I} (h : c a - c b = c d - c e) :
    residual v i₀ u c a - residual v i₀ u c b - (residual v i₀ u c d - residual v i₀ u c e) =
    v a - v b - (v d - v e) := by
  let M := Fintype.linearCombination ℝ (fun j => v (u j) - v i₀)
  have hh := congrArg M h
  rw [map_sub,map_sub] at hh
  change v a-v i₀-M (c a)-(v b-v i₀-M (c b)) -
    (v d-v i₀-M (c d)-(v e-v i₀-M (c e))) = _
  rw [sub_sub_sub_comm (v a-v i₀) (M (c a)),sub_sub_sub_comm (v d-v i₀) (M (c d)),hh,sub_sub_sub_cancel_right,
    sub_sub_sub_cancel_right,sub_sub_sub_cancel_right]

def restrict (π : E →+ G) (W : Submodule ℝ E) : W →+ G :=
  π.comp W.subtype.toAddMonoidHom

lemma projected (W : Submodule ℝ E) (M : E →ₗ[ℝ] (Y → ℝ))
    (hthin : ∀ (x : E) (R : ℝ), 0 ≤ R → (∀ i, |M x i| ≤ R) →
      ∃ w ∈ W, ‖x-w‖ ≤ 2^L*R)
    (x : E) (R : ℝ) (hR : 0 ≤ R) (hx : ∀ i, |M x i| ≤ R) :
    ‖Wᗮ.starProjection x‖ ≤ 2^L*R := by
  obtain ⟨w,hw,he⟩ := hthin x R hR hx
  rw [W.starProjection_orthogonal_val,Submodule.starProjection_minimal]
  exact (ciInf_le (f := fun z : W => ‖x-z.val‖) ⟨0,by rintro _ ⟨i,rfl⟩; exact norm_nonneg _⟩ (⟨w,hw⟩ : W)).trans he

lemma correction (W : Submodule ℝ E) (M : E →ₗ[ℝ] (Y → ℝ))
    (hthin : ∀ (x : E) (R : ℝ), 0 ≤ R → (∀ i, |M x i| ≤ R) →
      ∃ w ∈ W, ‖x-w‖ ≤ 2^L*R)
    (π : E →+ G) (F : I → G) (v : I → Y → ℝ) (hv : ∀ i y, |v i y| ≤ 1/100)
    (S : I → Prop) (i₀ : I) (u : Fin r → I) (c : I → Vec r)
    (hc : ∀ i, S i → ∀ j, |c i j| ≤ 1) (hR : ∀ i, S i → residual v i₀ u c i ∈ M.range) :
    ∃ f : I → G, (∀ i, S i → Close π (2^L*((r:ℝ)+1)) (F i-f i)) ∧
      ∀ a b d e, S a → S b → S d → S e → c a - c b = c d - c e →
        ∀ z, ‖z‖ ≤ 16 → π z = F a-F b-(F d-F e) → v a-v b-(v d-v e) = M z →
        Close (restrict π W) 16 (f a-f b-(f d-f e)) := by
  choose! g hg using hR
  let T := Wᗮ.starProjection
  refine ⟨fun i => F i - π (T (g i)),?_,?_⟩
  · intro i hi
    rw [sub_sub_cancel]
    refine ⟨_,projected W M hthin (g i) _ (by positivity) ?_,rfl⟩
    intro j
    rw [hg i hi]
    exact bound hv (hc i hi) _
  intro a b d e ha hb hd he h z hz hπ hM
  let y := g a-g b-(g d-g e)
  have hY : M (y-z) = 0 := by
    simp only [y,map_sub,hg a ha,hg b hb,hg d hd,hg e he,difference v i₀ u c h,hM,sub_self]
  have ht : T y = T z := by
    have ht' := projected W M hthin (y-z) 0 le_rfl (by simp [hY])
    rw [mul_zero,norm_le_zero_iff,map_sub,sub_eq_zero] at ht'
    exact ht'
  refine ⟨W.orthogonalProjectionOnto z,(W.norm_orthogonalProjectionOnto_apply_le z).trans hz,?_⟩
  change π (W.starProjection z) = _
  have heq : W.starProjection z = z - T y := by
    rw [ht]
    unfold T
    rw [W.starProjection_orthogonal_val,sub_sub_cancel]
  rw [heq,map_sub,hπ]
  simp only [y,map_sub]
  abel

#print axioms correction
end Correct
end Cyclic.Orders.NearFour.Metric
end
