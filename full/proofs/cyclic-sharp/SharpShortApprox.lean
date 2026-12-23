import SharpShortGrid

/-! Uniform, one-bounded trigonometric approximation by density and
rescaling. The number and sizes of the frequencies are unrestricted. -/

noncomputable section
namespace Cyclic.Sharp
open MeasureTheory Finset UnitAddTorus
open scoped Classical
set_option autoImplicit false

variable {d : ℕ} {η : ℝ}

theorem trig_dense (f : Torus d → ℂ) (hf : Continuous f) (hη : 0 < η) :
    ∃ (S : Finset (Z d)) (c : Poly d), ∀ x, ‖f x - trig S c x‖ ≤ η := by
  let F : C(Torus d, ℂ) := ⟨f,hf⟩
  let A := Submodule.span ℂ (Set.range (mFourier (d := Fin d)))
  have h : F ∈ closure (A : Set C(Torus d, ℂ)) := by
    rw [← Submodule.topologicalClosure_coe, show A.topologicalClosure = ⊤ from
      span_mFourier_closure_eq_top]
    exact Submodule.mem_top
  obtain ⟨g,hg,hfg⟩ := Metric.mem_closure_iff.mp h η hη
  obtain ⟨a,ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hg
  refine ⟨a.support,a,?_⟩
  intro x
  have he : g x = trig a.support a x := by
    rw [← ha,Finsupp.sum,ContinuousMap.sum_apply]
    simp only [ContinuousMap.smul_apply,smul_eq_mul,trig]
  rw [← he]
  rw [dist_eq_norm_sub] at hfg
  exact ((F-g).norm_coe_le_norm x).trans hfg.le

lemma rescale {x y : ℂ} (hx : ‖x‖ ≤ 1) (hη : 0 < η) (h : ‖x-y‖ ≤ η) :
    ‖(((1+η : ℝ)⁻¹):ℂ)*y‖ ≤ 1 ∧ ‖x - (((1+η : ℝ)⁻¹):ℂ)*y‖ ≤ η+η := by
  let a := (((1+η : ℝ)⁻¹):ℂ)
  have hp : 0 < 1+η := by positivity
  have hy : ‖y‖ ≤ 1+η := by
    have h' := norm_le_norm_sub_add y x
    rw [norm_sub_rev] at h'
    linarith only [hx,h,h']
  have h₁ : ‖a*y‖ ≤ 1 := by
    unfold a
    rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,
      inv_mul_le_iff₀ hp,mul_one]
    exact hy
  have hz : y - a*y = (η : ℂ)*(a*y) := by
    have he : (1+(η:ℂ))*a = 1 := by
      unfold a
      exact_mod_cast mul_inv_cancel₀ hp.ne'
    calc
      _ = (1+(η:ℂ))*a*y - a*y := by rw [he,one_mul]
      _ = _ := by ring
  refine ⟨h₁,(norm_sub_le_norm_sub_add_norm_sub _ y _).trans (add_le_add h ?_)⟩
  change ‖y - a*y‖ ≤ η
  rw [hz,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hη]
  exact mul_le_of_le_one_right hη.le h₁

theorem trig_approx (f : Torus d → ℂ) (hf : Continuous f) (hb : ∀ x, ‖f x‖ ≤ 1)
    (hη : 0 < η) : ∃ (S : Finset (Z d)) (c : Poly d),
      (∀ x, ‖trig S c x‖ ≤ 1) ∧ ∀ x, ‖f x - trig S c x‖ ≤ η := by
  obtain ⟨S,c,hc⟩ := trig_dense f hf (half_pos hη)
  let a := (((1+η/2 : ℝ)⁻¹):ℂ)
  have he (x) : trig S (fun m => a*c m) x = a*trig S c x := by
    simp only [trig,mul_sum,mul_assoc]
  refine ⟨S,fun m => a*c m,?_,?_⟩
  · intro x
    rw [he]
    exact (rescale (hb x) (half_pos hη) (hc x)).1
  · intro x
    rw [he]
    exact (rescale (hb x) (half_pos hη) (hc x)).2.trans_eq (add_halves η)

#print axioms trig_dense
#print axioms trig_approx
end Cyclic.Sharp
end
