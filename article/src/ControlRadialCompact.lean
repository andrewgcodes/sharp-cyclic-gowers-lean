import ControlRadialEscape

/-!
# Compactness of the feasible family

Intersect the homogeneous cone with a unit sphere. The dimension
hypothesis excludes every point with first coordinate zero, so dividing
by that coordinate maps this compact set onto the desired section.
-/
noncomputable section
namespace Cyclic.Control.Radial
open Module Finset
open scoped BigOperators RealInnerProductSpace
set_option autoImplicit false
variable {ι E : Type} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {V : ι → Submodule ℝ E} {α β : ℝ}

omit [FiniteDimensional ℝ E] in
lemma mass_continuous (x : E) : Continuous (fun B : Family ι E => mass B x) := by
  simp only [mass,Fintype.expect_eq_sum_div_card]
  fun_prop

omit [FiniteDimensional ℝ E] in
lemma cone_closed (V : ι → Submodule ℝ E) (β : ℝ) :
    IsClosed {p : ℝ × Family ι E | Feasible V β p.1 p.2} := by
  have he : {p : ℝ × Family ι E | Feasible V β p.1 p.2} =
      (⋂ i, ⋂ x ∈ (V i)ᗮ, {p : ℝ × Family ι E | p.2 i x = 0}) ∩
        (⋂ i, ⋂ x : E, {p : ℝ × Family ι E |
          β * ‖p.2 i x‖^2 ≤ p.1^2 * ‖x‖^2 + mass p.2 x}) := by
    ext p
    simp only [Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_iInter]
    exact ⟨fun h => ⟨h.vanish,h.bound⟩,fun h => ⟨h.1,h.2⟩⟩
  rw [he]
  refine IsClosed.inter (isClosed_iInter fun i => isClosed_iInter fun x =>
    isClosed_iInter fun _ => isClosed_eq ?_ continuous_const)
    (isClosed_iInter fun i => isClosed_iInter fun x => isClosed_le ?_ ?_)
  · fun_prop
  · fun_prop
  exact Continuous.add (by fun_prop) ((mass_continuous _).comp continuous_snd)

theorem feasible_compact (hα : 0 ≤ α) (hβ : α < β) (hd : Density V α) :
    IsCompact {B | Feasible V β 1 B} := by
  let S := Metric.sphere (0 : ℝ × Family ι E) 1 ∩ {p | Feasible V β p.1 p.2}
  have hc : IsCompact S := (isCompact_sphere _ _).inter_right (cone_closed _ _)
  have hn (p : ℝ × Family ι E) (hp : p ∈ S) : p.1 ≠ 0 := by
    intro h
    have hf : Feasible V β 0 p.2 := h ▸ hp.2
    have hz : p = 0 := Prod.ext h (no_escape hα hβ hd hf)
    have hs := hp.1
    simp [hz] at hs
  let f := fun p : ℝ × Family ι E => p.1⁻¹ • p.2
  have hcont : ContinuousOn f S :=
    (continuous_fst.continuousOn.inv₀ hn).smul continuous_snd.continuousOn
  have he : {B | Feasible V β 1 B} = f '' S := by
    ext B
    constructor
    · intro h
      let p : ℝ × Family ι E := (1,B)
      have h0 : p ≠ 0 := by simp [p]
      have hne := norm_ne_zero_iff.mpr h0
      refine ⟨‖p‖⁻¹ • p,⟨?_,?_⟩,?_⟩
      · rw [Metric.mem_sphere,dist_zero_right,norm_smul,norm_inv,Real.norm_of_nonneg
          (norm_nonneg _),inv_mul_cancel₀ hne]
      · exact Feasible.smul h _
      change (‖p‖⁻¹ * 1)⁻¹ • (‖p‖⁻¹ • B) = B
      rw [mul_one,inv_smul_smul₀ (inv_ne_zero hne)]
    rintro ⟨p,hp,rfl⟩
    have h := Feasible.smul hp.2 p.1⁻¹
    rw [inv_mul_cancel₀ (hn p hp)] at h
    exact h
  rw [he]
  exact hc.image_of_continuousOn hcont

omit [FiniteDimensional ℝ E] in
lemma feasible_zero (V : ι → Submodule ℝ E) (β : ℝ) : Feasible V β 1 0 := by
  refine ⟨fun _ _ _ => rfl,fun i x => ?_⟩
  simp only [Pi.zero_apply,zero_apply,norm_zero,zero_pow (by decide : 2 ≠ 0),
    mul_zero]
  exact add_nonneg (by positivity) (mass_nonneg _ _)

#print axioms cone_closed
#print axioms feasible_compact
end Cyclic.Control.Radial
