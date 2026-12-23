import ControlRadialGeometry

/-!
# Excluding nonzero homogeneous solutions by the dimension hypothesis

An escaping sequence would give an inequality with zero constant term.
Take traces over the range of a factor of the average quadratic form,
and apply the dimension condition to the range of its adjoint.
-/
noncomputable section
namespace Cyclic.Control.Radial
open Module Finset LinearMap
open scoped BigOperators RealInnerProductSpace
set_option autoImplicit false
variable {ι E : Type} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {V : ι → Submodule ℝ E} {B : Family ι E} {A : E →ₗ[ℝ] E} {β α t : ℝ}

/-- Simultaneously replace the maps by the largest ones supported on each
of the given subspaces, in the quadratic form supplied by A. -/
def update (V : ι → Submodule ℝ E) (A : E →ₗ[ℝ] E) : Family ι E :=
  fun i => (imageSpace A (V i)).starProjection.comp A.toContinuousLinearMap

omit [Fintype ι] in
lemma update_apply (V : ι → Submodule ℝ E) (A : E →ₗ[ℝ] E) (i : ι) (x : E) :
    update V A i x = (imageSpace A (V i)).starProjection (A x) := rfl

def Factors (A : E →ₗ[ℝ] E) (B : Family ι E) (β t : ℝ) : Prop :=
  ∀ x, β * ‖A x‖^2 = t^2 * ‖x‖^2 + mass B x

lemma improve (hβ : 0 < β) (h : Feasible V β t B) (hf : Factors A B β t)
    (i : ι) (x : E) : ‖B i x‖^2 ≤ ‖update V A i x‖^2 := by
  rw [update_apply]
  refine proj_bound (h.vanish i) (fun y => ?_) x
  apply le_of_mul_le_mul_left _ hβ
  rw [hf]
  exact h.bound i y

lemma improve_mass (hβ : 0 < β) (h : Feasible V β t B) (hf : Factors A B β t)
    (x : E) : mass B x ≤ mass (update V A) x :=
  expect_le_expect fun i _ => improve hβ h hf i x

lemma update_feasible (hβ : 0 < β) (h : Feasible V β t B) (hf : Factors A B β t) :
    Feasible V β t (update V A) := by
  refine ⟨fun i x hx => proj_vanish A (V i) hx,fun i x => ?_⟩
  rw [update_apply]
  calc
    _ ≤ β * ‖A x‖^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (Submodule.norm_starProjection_apply_le _ _) _) hβ.le
    _ = t^2 * ‖x‖^2 + mass B x := hf x
    _ ≤ _ := add_le_add_right (improve_mass hβ h hf x) _

def Density (V : ι → Submodule ℝ E) (α : ℝ) : Prop :=
  ∀ U : Submodule ℝ E, (𝔼 i, (finrank ℝ ↥(V i ⊓ U) : ℝ)) ≤ α * finrank ℝ U

lemma image_average (hd : Density V α) (A : E →ₗ[ℝ] E) :
    (𝔼 i, (finrank ℝ (imageSpace A (V i)) : ℝ)) ≤ α * finrank ℝ (LinearMap.range A) := by
  have h := hd (LinearMap.range (adjoint A))
  rw [finrank_range_adjoint] at h
  exact le_trans (expect_le_expect fun i _ => Nat.cast_le.mpr (image_rank A (V i))) h

lemma homogeneous_trace (hβ : 0 < β) (h : Feasible V β 0 B) (hf : Factors A B β 0) :
    β * finrank ℝ (LinearMap.range A) ≤ 𝔼 i, (finrank ℝ (imageSpace A (V i)) : ℝ) := by
  let U := LinearMap.range A
  have hp (i : ι) (x : E) :
      (imageSpace A (V i)).starProjection (U.starProjection x) =
        (imageSpace A (V i)).starProjection x :=
    DFunLike.congr_fun (Submodule.starProjection_comp_starProjection_of_le
      (show imageSpace A (V i) ≤ U from inf_le_left)) x
  have he (x : E) : β * ‖U.starProjection x‖^2 ≤
      𝔼 i, ‖(imageSpace A (V i)).starProjection x‖^2 := by
    obtain ⟨y,hy⟩ := U.starProjection_apply_mem x
    have h1 := hf y
    simp only [zero_pow (by decide : 2 ≠ 0),zero_mul,zero_add] at h1
    rw [← hy,h1]
    apply (improve_mass hβ h hf y).trans
    simp only [mass,update_apply,hy,hp,le_refl]
  let b := stdOrthonormalBasis ℝ E
  have hs := Finset.sum_le_sum (s := univ) fun j _ => he (b j)
  rw [← mul_sum,sum_project,← Finset.expect_sum_comm] at hs
  simp only [sum_project] at hs
  exact hs

theorem no_escape (hα : 0 ≤ α) (hβ : α < β) (hd : Density V α)
    (h : Feasible V β 0 B) : B = 0 := by
  have hb := hα.trans_lt hβ
  obtain ⟨A,ha⟩ := factor B 0 hb
  have htr := (homogeneous_trace hb h ha).trans (image_average hd A)
  have hr : finrank ℝ (LinearMap.range A) = 0 := by
    by_contra hn
    have hpos : 0 < (finrank ℝ (LinearMap.range A) : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    exact (mul_lt_mul_of_pos_right hβ hpos).not_ge htr
  have hz := range_eq_bot.mp (Submodule.finrank_eq_zero.mp hr)
  funext i
  apply ContinuousLinearMap.ext
  intro x
  have he := (h.bound i x).trans_eq (ha x).symm
  rw [hz,LinearMap.zero_apply,norm_zero] at he
  have hh := le_of_mul_le_mul_left he hb
  exact norm_eq_zero.mp ((sq_le_sq₀ (norm_nonneg _) le_rfl).mp hh |>.antisymm (norm_nonneg _))

#print axioms update_feasible
#print axioms homogeneous_trace
#print axioms no_escape
end Cyclic.Control.Radial
