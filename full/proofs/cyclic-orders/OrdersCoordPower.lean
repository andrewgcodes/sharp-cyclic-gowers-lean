import OrdersTorusDefs

/-! Measurable partial Fourier coefficients and conservation of their
total mass, with no injectivity assumption on the parametrization. -/
noncomputable section
namespace Cyclic.Orders.Toral
open Sharp MeasureTheory UnitAddTorus Filter
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
variable {X : Type} [AddCommGroup X] [MeasurableSpace X] [MeasurableAdd₂ X]
  {t : ℕ} (m : Measure X) [IsProbabilityMeasure m] (i : Torus t →+ X)
  {f : X → ℂ}

lemma unit_integral {Y : Type} [MeasurableSpace Y] {μ : Measure Y} [IsProbabilityMeasure μ]
    {g : Y → ℂ} (hb : ∀ y, ‖g y‖ ≤ 1) : ‖∫ y, g y ∂μ‖ ≤ 1 := by
  simpa using norm_integral_le_of_norm_le_const (μ := μ) (Eventually.of_forall hb)

lemma unit_square_le {Y : Type} [MeasurableSpace Y] {μ : Measure Y} [IsProbabilityMeasure μ]
    {g : Y → ℂ} (hb : ∀ y, ‖g y‖ ≤ 1) : (∫ y, ‖g y‖^2 ∂μ) ≤ 1 := by
  apply le_trans (integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
    (integrable_const (1:ℝ)) (Eventually.of_forall fun y =>
      pow_le_one₀ (norm_nonneg _) (hb y)))
  simp

omit [MeasurableSpace X] [MeasurableAdd₂ X] in
theorem partialCoeff_bound (hb : ∀ x, ‖f x‖ ≤ 1) (k : Z t) (x : X) :
    ‖partialCoeff i f k x‖ ≤ 1 := by
  rw [partialCoeff,coeff_integral]
  apply unit_integral
  intro v
  simpa only [norm_mul,Twist.m_norm,one_mul] using hb (x+i v)

theorem partialCoeff_measurable (hi : Measurable i) (hf : Measurable f) (k : Z t) :
    Measurable (partialCoeff i f k) := by
  have hm : Measurable (fun z : X × Torus t => mFourier (-k) z.2 * f (z.1+i z.2)) :=
    ((mFourier _).continuous.measurable.comp measurable_snd).mul
      (hf.comp (measurable_fst.add (hi.comp measurable_snd)))
  change Measurable (fun x => partialCoeff i f k x)
  simp only [partialCoeff,coeff_integral]
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := haar t)).measurable

omit [MeasurableSpace X] [MeasurableAdd₂ X] in
lemma partialCoeff_zero (i : Torus t →+ X) (f : X → ℂ) (x : X) :
    partialCoeff i f 0 x = ∫ v, f (x+i v) ∂haar t := by
  simp [partialCoeff,coeff_integral,mFourier_zero]

omit [MeasurableAdd₂ X] [IsProbabilityMeasure m] in
lemma energy_eq_power (f : X → ℂ) : energy m i f = power m i f 0 := by
  simp only [energy,power,partialCoeff_zero]

omit [MeasurableAdd₂ X] [IsProbabilityMeasure m] in
theorem power_nonneg (f : X → ℂ) (k : Z t) : 0 ≤ power m i f k :=
  integral_nonneg fun _ => sq_nonneg _

omit [MeasurableAdd₂ X] [IsProbabilityMeasure m] in
theorem energy_nonneg (f : X → ℂ) : 0 ≤ energy m i f :=
  integral_nonneg fun _ => sq_nonneg _

omit [MeasurableAdd₂ X] in
lemma power_le_one (hb : ∀ x, ‖f x‖ ≤ 1) (k : Z t) : power m i f k ≤ 1 :=
  unit_square_le (partialCoeff_bound i hb k)

omit [MeasurableAdd₂ X] in
theorem energy_bound (hb : ∀ x, ‖f x‖ ≤ 1) : energy m i f ≤ 1 := by
  rw [energy_eq_power]
  exact power_le_one m i hb _

section Parameters
variable {Y : Type} [MeasurableSpace Y] {F : Y → X → ℂ}

lemma measurable_partialCoeff (hi : Measurable i) (hF : Measurable (Function.uncurry F))
    (k : Z t) : Measurable (fun z : Y × X => partialCoeff i (F z.1) k z.2) := by
  have hm : Measurable (fun z : (Y × X) × Torus t =>
      mFourier (-k) z.2 * F z.1.1 (z.1.2+i z.2)) :=
    ((mFourier _).continuous.measurable.comp measurable_snd).mul
      (hF.comp (f := fun z : (Y × X) × Torus t => (z.1.1,z.1.2+i z.2))
        (measurable_fst.fst.prodMk (measurable_fst.snd.add (hi.comp measurable_snd))))
  simp only [partialCoeff,coeff_integral]
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := haar t)).measurable

theorem measurable_power (hi : Measurable i) (hF : Measurable (Function.uncurry F)) (k : Z t) :
    Measurable (fun a => power m i (F a) k) :=
  (((measurable_partialCoeff i hi hF k).norm.pow_const 2).stronglyMeasurable.integral_prod_right'
    (ν := m)).measurable

theorem measurable_energy (hi : Measurable i) (hF : Measurable (Function.uncurry F)) :
    Measurable (fun a => energy m i (F a)) := by
  simp only [energy_eq_power]
  exact measurable_power m i hi hF _
end Parameters

variable [m.IsAddLeftInvariant]

theorem power_hasSum (hi : Measurable i) (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1) :
    HasSum (power m i f) (∫ x, ‖f x‖^2 ∂m) := by
  let W := fun (k : Z t) (x : X) => ‖partialCoeff i f k x‖^2
  let g := fun x => ∫ v, ‖f (x+i v)‖^2 ∂haar t
  have hp (x : X) : HasSum (fun k => W k x) (g x) :=
    torus_parseval (MemLp.of_bound
      (hf.comp (measurable_const.add hi)).aestronglyMeasurable 1
      (Eventually.of_forall fun v => hb (x+i v)))
  have hm : Measurable (Function.uncurry (fun (x : X) (v : Torus t) => ‖f (x+i v)‖^2)) :=
    (hf.comp (measurable_fst.add (hi.comp measurable_snd))).norm.pow_const 2
  have hI : Integrable (Function.uncurry (fun (x : X) (v : Torus t) => ‖f (x+i v)‖^2))
      (m.prod (haar t)) := by
    apply Integrable.of_bound hm.aestronglyMeasurable 1
    refine Eventually.of_forall fun z => ?_
    simp only [Function.uncurry,Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (norm_nonneg _) (hb _)
  have hg : (∫ x, g x ∂m) = ∫ x, ‖f x‖^2 ∂m := by
    unfold g
    rw [integral_integral_swap hI]
    simp only [integral_add_right_eq_self (fun x => ‖f x‖^2)]
    simp
  rw [← hg]
  refine hasSum_integral_of_dominated_convergence (F := W) W
    (fun k => ((partialCoeff_measurable i hi hf k).norm.pow_const 2).aestronglyMeasurable)
    (fun k => Eventually.of_forall fun x => (Real.norm_of_nonneg (sq_nonneg _)).le)
    (Eventually.of_forall fun x => (hp x).summable) ?_ (Eventually.of_forall hp)
  exact hI.integral_prod_left.congr (Eventually.of_forall fun x => (hp x).tsum_eq.symm)

theorem power_summable (hi : Measurable i) (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1) :
    Summable (power m i f) := (power_hasSum m i hi hf hb).summable

theorem power_sum (hi : Measurable i) (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1) :
    (∑' k, power m i f k) = ∫ x, ‖f x‖^2 ∂m := (power_hasSum m i hi hf hb).tsum_eq

theorem power_bound (hi : Measurable i) (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1) :
    (∑' k, power m i f k) ≤ 1 := by
  rw [power_sum m i hi hf hb]
  exact unit_square_le hb

#print axioms measurable_power
#print axioms measurable_energy
#print axioms power_sum
#print axioms power_bound
end Cyclic.Orders.Toral
