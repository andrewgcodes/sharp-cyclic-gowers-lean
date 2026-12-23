import OrdersShortNearFourDefs

noncomputable section
namespace Cyclic.Orders.NearFour
open Module Finset
open scoped Classical BigOperators
set_option autoImplicit false

namespace Reduction
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Λ : Submodule ℤ E}

abbrev hull (Λ : Submodule ℤ E) := Submodule.span ℝ (Λ : Set E)
def LocallyFinite (Λ : Submodule ℤ E) := ∀ R : ℝ, {x : E | x ∈ Λ ∧ ‖x‖ ≤ R}.Finite

structure Pivot (Λ : Submodule ℤ E) where
  v : E
  mem : v ∈ Λ
  pos : 0 < ‖v‖
  minimal : ∀ x ∈ Λ, x ≠ 0 → ‖v‖ ≤ ‖x‖
  φ : E →ₗ[ℝ] ℝ
  unit : φ v = 1
  bound : ∀ x, |φ x| * ‖v‖ ≤ ‖x‖

theorem pivot (h : LocallyFinite Λ) (hn : ∃ x ∈ Λ, x ≠ 0) : Nonempty (Pivot Λ) := by
  obtain ⟨u,hu,hu'⟩ := hn
  let S := (h ‖u‖).toFinset.erase 0
  have hs (x : E) : x ∈ S ↔ x ≠ 0 ∧ x ∈ Λ ∧ ‖x‖ ≤ ‖u‖ := by simp [S]
  obtain ⟨v,hv,hmin⟩ := S.exists_min_image (fun x => ‖x‖)
    ⟨u,(hs u).mpr ⟨hu',hu,le_rfl⟩⟩
  obtain ⟨hv',hv₁,hv₂⟩ := (hs v).mp hv
  have hp := norm_pos_iff.mpr hv'
  obtain ⟨f,hf,hfv⟩ := exists_dual_vector ℝ v hp.ne'
  refine ⟨v,hv₁,hp,?_,‖v‖⁻¹ • f.toLinearMap,?_,?_⟩
  · intro x hx hx'
    rcases le_total ‖x‖ ‖u‖ with ht|ht
    · exact hmin x ((hs x).mpr ⟨hx',hx,ht⟩)
    · exact hv₂.trans ht
  · change ‖v‖⁻¹ * f v = 1
    simpa using congrArg (‖v‖⁻¹ * ·) hfv |>.trans (by simpa using inv_mul_cancel₀ hp.ne')
  · intro x
    have hb := f.le_opNorm x
    rw [hf,one_mul,Real.norm_eq_abs] at hb
    change |‖v‖⁻¹ * f x| * ‖v‖ ≤ _
    rwa [abs_mul,abs_of_pos (inv_pos.mpr hp),mul_comm _ |f x|,mul_assoc,inv_mul_cancel₀ hp.ne',mul_one]

namespace Pivot
variable (p : Pivot Λ)
def proj : E →ₗ[ℝ] E := LinearMap.id - p.φ.smulRight p.v
def image : Submodule ℤ E := Λ.map (p.proj.restrictScalars ℤ)

lemma proj_eq (x : E) : p.proj x = x - p.φ x • p.v := rfl
lemma proj_bound (x : E) : ‖p.proj x‖ ≤ 2*‖x‖ := by
  rw [p.proj_eq]
  apply (norm_sub_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs,two_mul]
  exact add_le_add le_rfl (p.bound x)

@[simp] lemma kill : p.proj p.v = 0 := by rw [p.proj_eq,p.unit,one_smul,sub_self]
@[simp] lemma proj_zero (x : E) : p.φ (p.proj x) = 0 := by
  rw [p.proj_eq,map_sub,map_smul,p.unit,smul_eq_mul,mul_one,sub_self]

lemma mem_image (x : E) : x ∈ p.image ↔ ∃ y ∈ Λ, p.proj y = x := Iff.rfl

lemma centered {x : E} (hx : x ∈ Λ) :
    ∃ y ∈ Λ, p.proj y = p.proj x ∧ ‖y‖ ≤ ‖p.proj x‖ + ‖p.v‖/2 ∧
      p.φ y = p.φ x - (round (p.φ x):ℝ) := by
  let y := x - (round (p.φ x)) • p.v
  have he : p.proj y = p.proj x := by simp [y]
  have hφ : p.φ y = p.φ x - (round (p.φ x):ℝ) := by simp [y,p.unit]
  refine ⟨y,Λ.sub_mem hx (Λ.smul_mem _ p.mem),he,?_,hφ⟩
  have hu : ‖p.φ y • p.v‖ ≤ ‖p.v‖/2 := by
    rw [norm_smul,Real.norm_eq_abs,hφ]
    linarith only [mul_le_mul_of_nonneg_right (abs_sub_round (p.φ x)) (norm_nonneg p.v)]
  rw [← he,p.proj_eq]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add le_rfl hu)

lemma kernel {x : E} (hx : x ∈ Λ) (hz : p.proj x = 0) :
    ∃ m : ℤ, p.φ x = (m:ℝ) := by
  obtain ⟨y,hy,_,hb,he⟩ := p.centered hx
  rw [hz,norm_zero] at hb
  have hy0 : y = 0 := by
    by_contra h
    linarith only [hb,p.minimal y hy h,p.pos]
  rw [hy0,map_zero] at he
  exact ⟨_,sub_eq_zero.mp he.symm⟩

lemma lift {x : E} (hx : x ∈ p.image) : ∃ y ∈ Λ, p.proj y = x ∧ ‖y‖ ≤ 2*‖x‖ := by
  by_cases hz : x = 0
  · subst x;exact ⟨0,Λ.zero_mem,map_zero _,by simp⟩
  obtain ⟨u,hu,rfl⟩ := (p.mem_image x).mp hx
  obtain ⟨y,hy,he,hb,_⟩ := p.centered hu
  have hn : y ≠ 0 := fun h => hz (by rw [← he,h,map_zero])
  exact ⟨y,hy,he,by linarith only [hb,p.minimal y hy hn]⟩

lemma finite (h : LocallyFinite Λ) : LocallyFinite p.image := by
  intro R
  apply ((h (2*R)).image p.proj).subset
  rintro x ⟨hx,hR⟩
  obtain ⟨y,hy,he,hb⟩ := p.lift hx
  exact ⟨y,⟨hy,hb.trans (by gcongr)⟩,he⟩

lemma descent : hull p.image < hull Λ := by
  constructor
  · apply Submodule.span_le.mpr
    intro x hx
    obtain ⟨y,hy,rfl⟩ := (p.mem_image x).mp hx
    exact (hull Λ).sub_mem (Submodule.subset_span hy)
      ((hull Λ).smul_mem _ (Submodule.subset_span p.mem))
  · intro h
    have hm : hull p.image ≤ LinearMap.ker p.φ := by
      apply Submodule.span_le.mpr
      intro x hx
      obtain ⟨y,_,rfl⟩ := (p.mem_image x).mp hx
      exact p.proj_zero y
    have hz : p.φ p.v = 0 := hm (h (Submodule.subset_span p.mem))
    exact one_ne_zero (p.unit.symm.trans hz)

end Pivot
end Reduction
end Cyclic.Orders.NearFour
end
