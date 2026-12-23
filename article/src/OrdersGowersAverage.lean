import OrdersGowersSplit
import OrdersCoordPower
import SharpGowersMatrixWeak

/-! Ordinary Haar cube averages are nonnegative. Averaging over any
measurably parametrized subtorus dominates the squared global mean. -/
noncomputable section
namespace Cyclic.Orders.Toral
open MeasureTheory Sharp
open scoped Classical ComplexConjugate BigOperators ENNReal
set_option autoImplicit false
variable {X : Type} [AddCommGroup X] [MeasurableSpace X] {J t : ℕ}
variable {f g : X → ℂ} {F : Args J X → X → ℂ}


variable [MeasurableAdd₂ X] (m : Measure X) [IsProbabilityMeasure m]

lemma mean_derivs_integrable (J : ℕ) (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1) :
    Integrable (fun a : Args J X => ∫ x, derivs f a x ∂m) (law m J) := by
  exact Integrable.of_bound ((derivs_measurable J hf).stronglyMeasurable.integral_prod_right
    (ν := m)).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun a =>
      unit_integral (derivs_unit hb a))

lemma mean_derivs_sq_integrable (J : ℕ) (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1) :
    Integrable (fun a : Args J X => ‖∫ x, derivs f a x ∂m‖^2) (law m J) := by
  have hm := (derivs_measurable J hf).stronglyMeasurable.integral_prod_right (ν := m)
  apply Integrable.of_bound (hm.measurable.norm.pow_const (2:ℕ)).aestronglyMeasurable 1
  exact Filter.Eventually.of_forall fun a => by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (norm_nonneg _) (unit_integral (derivs_unit hb a))

variable [m.IsAddLeftInvariant] {i : Torus t →+ X}

theorem delta_mean (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1) :
    (∫ u, ∫ x, Gowers.delta u f x ∂m ∂m) = (↑(‖∫ x, f x ∂m‖^2) : ℂ) := by
  have hi : Integrable (Function.uncurry (fun u x => Gowers.delta u f x)) (m.prod m) := by
    have he : Measurable (fun z : X × X => Gowers.delta z.1 f z.2) :=
      (hf.comp measurable_snd).mul
        (Complex.continuous_conj.measurable.comp (hf.comp (measurable_snd.add measurable_fst)))
    exact Integrable.of_bound he.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun _ => delta_unit hb _ _)
  rw [integral_integral_swap hi]
  simp only [Gowers.delta,integral_const_mul,integral_conj,integral_add_left_eq_self,
    integral_mul_const,Complex.mul_conj',Complex.ofReal_pow]

theorem avg_succ (J : ℕ) (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1) :
    avg m (J+1) f = ↑(∫ a, ‖∫ x, derivs f a x ∂m‖^2 ∂law m J) := by
  change (∫ a, ∫ x, derivs f a x ∂m ∂law m (J+1)) = _
  rw [integral_cons m (mean_derivs_integrable m _ hf hb),← integral_complex_ofReal]
  refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
  simp only [derivs_succ J f,more_cons]
  exact delta_mean m (derivs_measurable _ hf).of_uncurry_left (derivs_unit hb a)

theorem avg_eq (J : ℕ) (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1) :
    ‖avg m (J+1) f‖ = ∫ a, ‖∫ x, derivs f a x ∂m‖^2 ∂law m J := by
  rw [avg_succ m J hf hb,Complex.norm_real,
    Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]

theorem mean_sq_le_energy (hi : Measurable i) (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1) :
    ‖∫ x, f x ∂m‖^2 ≤ energy m i f := by
  let g := fun x v => f (x+i v)
  have hg : Measurable (Function.uncurry g) :=
    hf.comp (measurable_fst.add (hi.comp measurable_snd))
  have hI : Integrable (Function.uncurry g) (m.prod (haar t)) :=
    Integrable.of_bound hg.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun _ => hb _)
  have he : (∫ x, ∫ v, g x v ∂haar t ∂m) = ∫ x, f x ∂m := by
    rw [integral_integral_swap hI]
    simp only [g,integral_add_right_eq_self,integral_const,probReal_univ,one_smul]
  rw [← he]
  have hs : Integrable (fun x => ‖∫ v, g x v ∂haar t‖^2) m := by
    have hm := hg.stronglyMeasurable.integral_prod_right (ν := haar t)
    apply Integrable.of_bound (hm.measurable.norm.pow_const (2:ℕ)).aestronglyMeasurable 1
    refine Filter.Eventually.of_forall fun x => ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (norm_nonneg _) (unit_integral fun _ => hb _)
  exact MatrixCoeff.norm_mean_sq (by simp) hI.integral_prod_left hs fun _ => le_rfl

theorem avg_le_score (J : ℕ) (hi : Measurable i) (hf : Measurable f)
    (hb : ∀ x, ‖f x‖ ≤ 1) :
    ‖avg m (J+1) f‖ ≤ score m i (derivs (J := J) f) := by
  rw [avg_eq m J hf hb,score]
  have hF := derivs_measurable J hf
  have hs : Integrable (fun a : Args J X => energy m i (derivs f a)) (law m J) := by
    apply Integrable.of_bound (measurable_energy m i hi hF).aestronglyMeasurable 1
    refine Filter.Eventually.of_forall fun a => ?_
    rw [Real.norm_of_nonneg (energy_nonneg _ _ _)]
    exact energy_bound m i (derivs_unit hb _)
  exact integral_mono (mean_derivs_sq_integrable m J hf hb) hs fun a =>
    mean_sq_le_energy m hi hF.of_uncurry_left (derivs_unit hb a)

#print axioms avg_eq
#print axioms avg_le_score

end Cyclic.Orders.Toral
end
