import SharpShortBessel
import CoordDecoder
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-! Approximation with a bounded readout and an error uniform in the
size and rank of the finite Fourier set chosen after approximation. -/
noncomputable section
namespace Cyclic.Sharp.Assembly
open MeasureTheory UnitAddTorus Finset
open scoped Classical ENNReal
set_option autoImplicit false

variable {d : ℕ} {f g : Torus d → ℂ}

lemma clip_continuous : Continuous Coord.clip := by
  have h : LipschitzWith 1 Coord.clip := by
    apply LipschitzWith.of_dist_le_mul
    intro z w
    simpa only [dist_eq_norm_sub,NNReal.coe_one,one_mul] using Coord.clip_contract z w
  exact h.continuous

lemma mem_square (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1) :
    MemLp f 2 (haar d) := MemLp.of_bound hf.aestronglyMeasurable 1
      (Filter.Eventually.of_forall hb)

theorem bounded_approx (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1)
    {η : ℝ} (hη : 0 < η) :
    ∃ g : Torus d → ℂ, Continuous g ∧ (∀ x, ‖g x‖ ≤ 1) ∧
      (∫ x, ‖f x - g x‖ ∂haar d) ≤ η ∧
      ∀ W : Finset (Z d), mass (mFourierCoeff g) W ≤ 2 * mass (mFourierCoeff f) W + 4 * η := by
  have h2 := mem_square hf hb
  have h1 := h2.integrable (by norm_num)
  obtain ⟨u,hu,hi⟩ := h1.exists_boundedContinuous_integral_sub_le hη
  let g := fun x => Coord.clip (u x)
  have hg : Continuous g := clip_continuous.comp u.continuous
  have hg' (x) : ‖g x‖ ≤ 1 := Coord.norm_clip _
  have hg2 := mem_square hg.measurable hg'
  have he (x) : ‖f x - g x‖ ≤ ‖f x - u x‖ := by
    simpa only [g,Coord.clip_eq (hb x)] using Coord.clip_contract (f x) (u x)
  refine ⟨g,hg,hg',?_,?_⟩
  · apply le_trans _ hu
    exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
      (h1.sub hi).norm (Filter.Eventually.of_forall he)
  intro W
  have hs : (∫ x, ‖g x - f x‖^2 ∂haar d) ≤ 2 * η := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2))
    rw [← integral_const_mul]
    apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      ((h1.sub hi).norm.const_mul _)
    filter_upwards with x
    have ht : ‖f x - g x‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [hb x,hg' x])
    change ‖g x - f x‖ ^ 2 ≤ _
    rw [norm_sub_rev,sq]
    exact mul_le_mul ht (he x) (norm_nonneg _) (by norm_num)
  linarith only [torus_mass_le f g h2 hg2 W,hs]

theorem ae_same (h : f =ᵐ[haar d] g) (k : ℕ) :
    torusU k f = torusU k g ∧ mFourierCoeff f = mFourierCoeff g := by
  constructor
  · suffices torusAvg k f = torusAvg k g by rw [torusU,torusU,this]
    apply integral_congr_ae
    filter_upwards with v
    apply integral_congr_ae
    have he : ∀ᵐ x ∂haar d, ∀ w : Finset (Fin k),
        f (Gowers.vertex v x w) = g (Gowers.vertex v x w) := by
      rw [ae_all_iff]
      intro w
      exact (quasiMeasurePreserving_add_right (haar d) (∑ i ∈ w, v i)).ae h
    filter_upwards [he] with x hx
    apply prod_congr rfl
    intro w _
    exact congrArg _ (hx w)
  · funext m
    rw [coeff_integral,coeff_integral]
    exact integral_congr_ae (Filter.EventuallyEq.mul Filter.EventuallyEq.rfl h)

lemma representative (hf : AEStronglyMeasurable f (haar d)) (hb : ∀ᵐ x ∂haar d, ‖f x‖ ≤ 1) :
    ∃ g : Torus d → ℂ, Measurable g ∧ (∀ x, ‖g x‖ ≤ 1) ∧ f =ᵐ[haar d] g := by
  refine ⟨fun x => Coord.clip (hf.mk f x),
    clip_continuous.measurable.comp hf.stronglyMeasurable_mk.measurable,
    fun _ => Coord.norm_clip _,?_⟩
  filter_upwards [hb,hf.ae_eq_mk] with x hx he
  rw [← he,Coord.clip_eq hx]

#print axioms bounded_approx
#print axioms ae_same
end Cyclic.Sharp.Assembly
