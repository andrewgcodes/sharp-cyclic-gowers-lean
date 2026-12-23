import OrdersCoordPower

/-! Power is the Fourier coefficient of the autocorrelation pulled
back to the torus. With the convention Δᵥf(x) = f(x) conj(f(x+v)),
the integrand conjugates both the character and this derivative. -/
noncomputable section
namespace Cyclic.Orders.Toral
open Sharp MeasureTheory UnitAddTorus Filter
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
variable {X : Type} [AddCommGroup X] [MeasurableSpace X] [MeasurableAdd₂ X]
  {t : ℕ} (m : Measure X) [IsProbabilityMeasure m] (i : Torus t →+ X)
  {f : X → ℂ}

def orbitCorr (m : Measure X) (i : Torus t →+ X) (f : X → ℂ) (v : Torus t) :=
  ∫ x, conj (Gowers.delta (i v) f x) ∂m

omit [MeasurableAdd₂ X] in
lemma orbitCorr_bound (hb : ∀ x, ‖f x‖ ≤ 1) (v : Torus t) : ‖orbitCorr m i f v‖ ≤ 1 := by
  apply unit_integral
  intro x
  simp only [Gowers.delta,norm_mul,Complex.norm_conj]
  exact mul_le_one₀ (hb _) (norm_nonneg _) (hb _)

lemma orbitCorr_measurable (hi : Measurable i) (hf : Measurable f) :
    Measurable (orbitCorr m i f) := by
  have hm : Measurable (fun p : Torus t × X => conj (Gowers.delta (i p.1) f p.2)) := by
    unfold Gowers.delta
    fun_prop
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := m)).measurable

private def row (i : Torus t →+ X) (f : X → ℂ) (x : X) (v : Torus t) :=
  Twist.ac (fun w => f (x+i w)) v

omit [MeasurableSpace X] [MeasurableAdd₂ X] in
private lemma row_eq (f : X → ℂ) (x : X) (v : Torus t) :
    row i f x v = ∫ w, conj (Gowers.delta (i v) f (x+i w)) ∂haar t := by
  simp only [row,Twist.ac,Gowers.delta,map_mul,Complex.conj_conj,map_add,add_assoc]

omit [MeasurableSpace X] [MeasurableAdd₂ X] in
private lemma row_bound (hb : ∀ x, ‖f x‖ ≤ 1) (x : X) (v : Torus t) :
    ‖row i f x v‖ ≤ 1 :=
  (Twist.ac_bound (g := fun w => f (x+i w)) (fun _ => hb _) v).trans_eq (one_mul _)

private lemma row_measurable (hi : Measurable i) (hf : Measurable f) :
    Measurable (Function.uncurry (row i f)) := by
  have hm : Measurable (fun p : (X × Torus t) × Torus t =>
      conj (Gowers.delta (i p.1.2) f (p.1.1+i p.2))) := by
    unfold Gowers.delta
    fun_prop
  change Measurable (fun z : X × Torus t => row i f z.1 z.2)
  simp only [row_eq]
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := haar t)).measurable

variable [m.IsAddLeftInvariant]

private lemma row_avg (hi : Measurable i) (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1) (v : Torus t) :
    (∫ x, row i f x v ∂m) = orbitCorr m i f v := by
  have hI : Integrable (Function.uncurry (fun (x : X) (w : Torus t) =>
      conj (Gowers.delta (i v) f (x+i w)))) (m.prod (haar t)) := by
    refine Integrable.of_bound (show Measurable _ by
      unfold Function.uncurry Gowers.delta; fun_prop).aestronglyMeasurable 1
        (Eventually.of_forall fun p => ?_)
    simp only [Function.uncurry,Gowers.delta,norm_mul,Complex.norm_conj]
    exact mul_le_one₀ (hb _) (norm_nonneg _) (hb _)
  simp only [row_eq]
  rw [integral_integral_swap hI]
  simp only [integral_add_right_eq_self (fun x => conj (Gowers.delta (i v) f x))]
  simp [orbitCorr]

theorem power_coeff (hi : Measurable i) (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1) (k : Z t) :
    (↑(power m i f k) : ℂ) = mFourierCoeff (orbitCorr m i f) k := by
  have he (x : X) :
      (↑(‖partialCoeff i f k x‖^2) : ℂ) =
        ∫ v, mFourier (-k) v * row i f x v ∂haar t := by
    have hm : Measurable (fun v => f (x+i v)) := hf.comp (measurable_const.add hi)
    exact (Twist.ac_coeff hm (fun _ => hb _) k).symm.trans (coeff_integral _ _)
  have hI : Integrable (Function.uncurry (fun x v => mFourier (-k) v * row i f x v))
      (m.prod (haar t)) := by
    refine Integrable.of_bound (((mFourier (-k)).continuous.measurable.comp measurable_snd).mul
      (row_measurable i hi hf)).aestronglyMeasurable 1 (Eventually.of_forall fun z => ?_)
    simp only [Function.uncurry,norm_mul,Twist.m_norm,one_mul]
    exact row_bound i hb _ _
  rw [power,← integral_complex_ofReal,coeff_integral]
  simp only [he]
  rw [integral_integral_swap hI]
  simp only [integral_const_mul,row_avg m i hi hf hb]

theorem power_corr (hi : Measurable i) (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1) (k : Z t) :
    (↑(power m i f k) : ℂ) =
      ∫ v, conj (mFourier k v) * (∫ x, conj (Gowers.delta (i v) f x) ∂m) ∂haar t := by
  rw [power_coeff m i hi hf hb,coeff_integral]
  simp only [mFourier_neg,orbitCorr]

#print axioms power_coeff
#print axioms power_corr
end Cyclic.Orders.Toral
