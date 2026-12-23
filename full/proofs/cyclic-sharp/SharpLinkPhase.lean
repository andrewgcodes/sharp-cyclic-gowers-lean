import SharpPartnersReflect
import SharpPartnersConcentrationMasks

/-! Changing a phase by a scalar at each vertex preserves the
two-face factorization. A signed one-vertex cut controls its full cube. -/

noncomputable section
namespace Cyclic.Sharp.Reflect
open MeasureTheory Finset
open scoped Classical ComplexConjugate
set_option autoImplicit false

variable {E : Type} [AddCommGroup E] [MeasurableSpace E] [MeasurableAdd₂ E]
  {T : Star.Param E → ℂ} {f A : E → ℂ}

theorem Phase.change (h : Phase T) (ha : Measurable A) (hu : ∀ x, ‖A x‖ = 1) :
    Phase (integrand T (same A)) := by
  have hm := Star.full_masked ha
  refine ⟨integrand_measurable h hm,?_,?_⟩
  · intro z
    simp only [integrand_norm h,same,hu,prod_const_one]
  intro i
  obtain ⟨t,ht,ht₁,ht₂⟩ := h.split i
  refine ⟨fun u => part i t (same A) u.1 u.2,part_meas hm ht i,?_,?_⟩
  · intro u
    simp only [part,norm_mul,ht₁,Gowers.face,norm_prod,Gowers.norm_twist,same,hu,
      prod_const_one,one_mul]
  intro z
  exact (congrFun (dual_identity (show Factor T i t from ⟨ht,ht₂⟩) (same A)) z).symm

omit [MeasurableSpace E] [MeasurableAdd₂ E] in
theorem change_value (T : Star.Param E → ℂ) (f : E → ℂ) (hu : ∀ x, ‖A x‖ = 1) :
    integrand (integrand T (same (fun x => conj (A x)))) (same (fun x => A x * f x)) =
      integrand T (same f) := by
  funext z
  simp only [integrand,Gowers.cube,same,mul_assoc,← prod_mul_distrib,← Gowers.twist_mul]
  have e (x : E) : conj (A x) * (A x * f x) = f x := by
    rw [← mul_assoc,Complex.conj_mul',hu,Complex.ofReal_one,one_pow,one_mul]
  simp only [e]

variable [MeasurableNeg E] {m : Measure E} [SFinite m] [m.IsAddLeftInvariant]

theorem masked_lower (hp : Star.Base m (Star.power f)) (hT : Phase T) (hf : Measurable f)
    {B : Set E} (hB : MeasurableSet B) {δ : ℝ} (hd : 0 ≤ δ)
    (hs : δ ≤ (mixed m T (atBase f B)).re) :
    δ^16 ≤ (mixed m T (same (B.indicator f))).re := by
  have hh := gcs_one hp hT (base_mask hB hf) ∅
  simp only [atBase,if_true] at hh
  have hi : Masked (Star.power f) (same (B.indicator f)) := by
    have h := base_mask hB hf
    have he : atBase f B ∅ = B.indicator f := by simp [atBase]
    exact ⟨fun _ => hf.indicator hB,fun _ x => he ▸ h.bound ∅ x⟩
  obtain ⟨t,ht,_,he⟩ := hT.split 0
  have h := positive_off hp hT (show Factor T 0 t from ⟨ht,he⟩) hi
  rw [show off (same (B.indicator f)) 0 = same (B.indicator f) by rfl] at h
  have h' := (pow_le_pow_left₀ hd (hs.trans (Complex.re_le_norm _)) 16).trans hh
  rw [h, Complex.norm_real,Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at h'
  rw [h,Complex.ofReal_re]
  exact h'

#print axioms Phase.change
#print axioms change_value
#print axioms masked_lower
end Cyclic.Sharp.Reflect
end
