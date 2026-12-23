import ControlRadialFactor

/-!
# Projecting through a linear factor

Among maps vanishing on Vᗮ whose squared norm is dominated by ‖Ax‖²,
the largest possible squared norm is attained by projecting Ax onto
range(A) ∩ (A Vᗮ)ᗮ. This description also covers singular A.
-/
noncomputable section
namespace Cyclic.Control.Radial
open Module Finset LinearMap
open scoped BigOperators RealInnerProductSpace
set_option autoImplicit false
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def imageSpace (A : E →ₗ[ℝ] E) (V : Submodule ℝ E) :=
  LinearMap.range A ⊓ (Vᗮ.map A)ᗮ

lemma project_formula (A : E →ₗ[ℝ] E) (V : Submodule ℝ E) (x : E) :
    (imageSpace A V).starProjection (A x) = A x - (Vᗮ.map A).starProjection (A x) := by
  let L := Vᗮ.map A
  have hL : L ≤ LinearMap.range A := by
    rintro _ ⟨y,_,rfl⟩
    exact ⟨y,rfl⟩
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ⟨?_,?_⟩ ?_
  · exact (LinearMap.range A).sub_mem (mem_range_self _ _) (hL (L.starProjection_apply_mem _))
  · exact L.sub_starProjection_mem_orthogonal _
  intro y hy
  rw [sub_sub_cancel]
  exact hy.2 _ (L.starProjection_apply_mem _)

lemma proj_bound {A : E →ₗ[ℝ] E} {V : Submodule ℝ E} {B : E →L[ℝ] E}
    (hv : ∀ x ∈ Vᗮ, B x = 0) (hb : ∀ x, ‖B x‖^2 ≤ ‖A x‖^2) (x : E) :
    ‖B x‖^2 ≤ ‖(imageSpace A V).starProjection (A x)‖^2 := by
  obtain ⟨y,hy,he⟩ := (Vᗮ.map A).starProjection_apply_mem (A x)
  have h := hb (x-y)
  rw [map_sub,hv y hy,sub_zero,map_sub,he] at h
  rw [project_formula]
  exact h

lemma proj_vanish (A : E →ₗ[ℝ] E) (V : Submodule ℝ E) {x : E} (hx : x ∈ Vᗮ) :
    (imageSpace A V).starProjection (A x) = 0 := by
  rw [project_formula,Submodule.starProjection_eq_self_iff.mpr
    (show A x ∈ Vᗮ.map A from ⟨x,hx,rfl⟩),sub_self]

lemma adj_mem (A : E →ₗ[ℝ] E) (V : Submodule ℝ E) (x : E) :
    adjoint A x ∈ V ↔ x ∈ (Vᗮ.map A)ᗮ := by
  have he : adjoint A x ∈ V ↔ adjoint A x ∈ Vᗮᗮ := by rw [Submodule.orthogonal_orthogonal]
  rw [he,Submodule.mem_orthogonal,Submodule.mem_orthogonal]
  constructor
  · rintro h _ ⟨y,hy,rfl⟩
    rw [← adjoint_inner_right]
    exact h y hy
  intro h y hy
  rw [adjoint_inner_right]
  exact h _ ⟨y,hy,rfl⟩

lemma adj_inj {A : E →ₗ[ℝ] E} {x : E} (hx : x ∈ LinearMap.range A)
    (he : adjoint A x = 0) : x = 0 := by
  obtain ⟨y,hy⟩ := hx
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  exact (congrArg (fun v : E => ⟪v,x⟫) hy.symm).trans
    ((adjoint_inner_right A y x).symm.trans (by rw [he,inner_zero_right]))

lemma image_rank (A : E →ₗ[ℝ] E) (V : Submodule ℝ E) :
    finrank ℝ (imageSpace A V) ≤ finrank ℝ ↥(V ⊓ LinearMap.range (adjoint A)) := by
  let R : imageSpace A V →ₗ[ℝ] ↥(V ⊓ LinearMap.range (adjoint A)) :=
    ((adjoint A).comp (imageSpace A V).subtype).codRestrict _
      (fun x => ⟨(adj_mem A V x).mpr x.property.2,⟨x,rfl⟩⟩)
  apply LinearMap.finrank_le_finrank_of_injective (f := R)
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro x hx
  exact Subtype.ext (adj_inj x.property.1 (congrArg Subtype.val hx))

lemma image_regular (A : E →ₗ[ℝ] E) (ha : Function.Surjective A) :
    ∃ T : E ≃ₗ[ℝ] E, ∀ V : Submodule ℝ E, V.map T.toLinearMap = imageSpace A V := by
  have hj : Function.Injective (adjoint A) := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    exact fun x h => adj_inj (ha x) h
  let T := (LinearEquiv.ofBijective (adjoint A) ⟨hj,surjective_of_injective hj⟩).symm
  refine ⟨T,fun V => ?_⟩
  simp only [imageSpace,range_eq_top.mpr ha,top_inf_eq]
  ext x
  rw [← adj_mem,Submodule.mem_map]
  constructor
  · rintro ⟨v,hv,rfl⟩
    change T.symm (T v) ∈ V
    rwa [T.symm_apply_apply]
  exact fun hx => ⟨T.symm x,hx,T.apply_symm_apply _⟩

lemma sum_project {κ : Type} [Fintype κ] (b : OrthonormalBasis κ ℝ E) (V : Submodule ℝ E) :
    (∑ j, ‖V.starProjection (b j)‖^2) = finrank ℝ V := by
  let v := stdOrthonormalBasis ℝ V
  have he (j : κ) :
      ‖V.starProjection (b j)‖^2 = ∑ k, ⟪(v k : E),b j⟫^2 := by
    change ‖V.orthogonalProjectionOnto (b j)‖^2 = _
    rw [← v.sum_sq_inner_right]
    simp only [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  simp only [he]
  rw [Finset.sum_comm]
  simp only [b.sum_sq_inner_left,← Submodule.coe_norm,v.norm_eq_one,one_pow,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]

#print axioms proj_bound
#print axioms image_rank
#print axioms image_regular
#print axioms sum_project
end Cyclic.Control.Radial
