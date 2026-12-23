import OrdersTorusDefs
import SharpShortThickAverage

/-! Averaging along a subtorus preserves coefficients trivial there.
We apply Bessel before changing the base point. Neither homomorphism
needs to be injective, and the torus dimensions may vanish. -/

noncomputable section
namespace Cyclic.Orders.Toral
open MeasureTheory Finset Sharp UnitAddTorus
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {d t r : ℕ}

namespace Projection
variable {X : Type} [AddCommGroup X] [MeasurableSpace X] [MeasurableAdd₂ X]
    (i : Torus t →+ X) {f : X → ℂ}

def mean (i : Torus t →+ X) (f : X → ℂ) (x : X) := ∫ v, f (x+i v) ∂haar t

lemma mean_meas (hi : Measurable i) (hf : Measurable f) : Measurable (mean i f) := by
  have hm : Measurable (fun z : X × Torus t => f (z.1 + i z.2)) :=
    hf.comp (measurable_fst.add (hi.comp measurable_snd))
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

omit [MeasurableSpace X] [MeasurableAdd₂ X] in
lemma mean_unit (hb : ∀ x, ‖f x‖ ≤ 1) (x : X) : ‖mean i f x‖ ≤ 1 := by
  simpa using! norm_integral_le_of_norm_le_const (μ := haar t)
    (f := fun v => f (x+i v)) (Filter.Eventually.of_forall fun _ => hb _)

lemma mean_sq_int (m : Measure X) [IsFiniteMeasure m] (hi : Measurable i)
    (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1) :
    Integrable (fun x => ‖mean i f x‖^2) m := by
  refine Integrable.of_bound ((mean_meas i hi hf).norm.pow_const 2).aestronglyMeasurable 1 ?_
  refine Filter.Eventually.of_forall fun x => ?_
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_one₀ (norm_nonneg _) (mean_unit i hb x)

lemma coeff_sq_int (m : Measure X) [IsFiniteMeasure m] (hi : Measurable i)
    (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1) (k : Z t) :
    Integrable (fun x => ‖partialCoeff i f k x‖^2) m := by
  have hm : Measurable (fun z : X × Torus t => mFourier (-k) z.2 * f (z.1 + i z.2)) :=
    ((mFourier _).continuous.measurable.comp measurable_snd).mul
      (hf.comp (measurable_fst.add (hi.comp measurable_snd)))
  have hc : Measurable (partialCoeff i f k) :=
    (hm.stronglyMeasurable.integral_prod_right' (ν := haar t)).measurable
  refine Integrable.of_bound (hc.norm.pow_const 2).aestronglyMeasurable 1 ?_
  refine Filter.Eventually.of_forall fun x => ?_
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  refine pow_le_one₀ (norm_nonneg _) ?_
  have he (v : Torus t) : ‖mFourier (-k) v * f (x+i v)‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (((mFourier (-k)).norm_coe_le_norm _).trans_eq
      mFourier_norm)).trans (hb _)
  simpa using! norm_integral_le_of_norm_le_const (μ := haar t)
    (Filter.Eventually.of_forall he)

lemma bessel {g : Torus t → ℂ} (hg : Measurable g) (hb : ∀ x, ‖g x‖ ≤ 1)
    (j : Torus r →+ Torus t) (hj : Measurable j)
    (W : Finset (Z t)) (hW : ∀ k ∈ W, ∀ z, mFourier k (j z) = 1) :
    ∑ k ∈ W, ‖mFourierCoeff g k‖^2 ≤ ∫ v, ‖mean j g v‖^2 ∂haar t := by
  have h : MemLp (mean j g) 2 (haar t) :=
    MemLp.of_bound (mean_meas j hj hg).aestronglyMeasurable 1
      (Filter.Eventually.of_forall (mean_unit j hb))
  refine le_trans (le_of_eq ?_) (torus_bessel h W)
  refine sum_congr rfl fun k hk => ?_
  exact congrArg (fun z : ℂ => ‖z‖^2) (Thick.haar_average_coeff hg hb hj k (hW k hk)).symm

end Projection

open Projection
variable {X : Type} [AddCommGroup X] [MeasurableSpace X] [MeasurableAdd₂ X]

theorem nested (m : Measure X) [IsProbabilityMeasure m] [m.IsAddLeftInvariant]
    (i : Torus t →+ X) (hi : Measurable i) (j : Torus r →+ Torus t) (hj : Measurable j)
    {f : X → ℂ} (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1)
    (W : Finset (Z t)) (hW : ∀ k ∈ W, ∀ z, mFourier k (j z) = 1) :
    ∑ k ∈ W, power m i f k ≤ energy m (i.comp j) f := by
  let P := fun x => ‖mean (i.comp j) f x‖^2
  have hp : Measurable P := (mean_meas (i.comp j) (hi.comp hj) hf).norm.pow_const 2
  have hshift (v : Torus t) : (∫ x, P (x+i v) ∂m) = energy m (i.comp j) f := by
    simp_rw [add_comm _ (i v)]
    exact integral_add_left_eq_self P (i v)
  have ht : Integrable (Function.uncurry fun x v => P (x+i v)) (m.prod (haar t)) := by
    refine Integrable.of_bound (hp.comp (measurable_fst.add
      (hi.comp measurable_snd))).aestronglyMeasurable 1 ?_
    refine Filter.Eventually.of_forall fun z => ?_
    dsimp only [Function.uncurry,P]
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (norm_nonneg _) (mean_unit _ hb _)
  have he : (∫ x, ∫ v, P (x+i v) ∂haar t ∂m) = energy m (i.comp j) f := by
    rw [integral_integral_swap ht]
    simp only [hshift,integral_const,probReal_univ,one_smul]
  have hk (k : Z t) (_ : k ∈ W) := coeff_sq_int i m hi hf hb k
  unfold power
  rw [← integral_finsetSum _ hk,← he]
  refine integral_mono (integrable_finsetSum _ hk) ht.integral_prod_left ?_
  intro x
  have hg : Measurable (fun v => f (x+i v)) := hf.comp (measurable_const.add hi)
  have hx := bessel hg (fun _ => hb _) j hj W hW
  simpa only [mean,P,map_add,add_assoc,AddMonoidHom.comp_apply] using! hx

#print axioms nested
end Cyclic.Orders.Toral
end
