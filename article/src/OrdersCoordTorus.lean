import OrdersCoordCorr

/-! Averaging energy over the full shift group gives the sum of
squared partial masses. We exchange the full shift and the torus shift,
then apply Parseval to the torus autocorrelation. -/
noncomputable section
namespace Cyclic.Orders.Toral
open Sharp MeasureTheory UnitAddTorus Filter
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
variable {X : Type} [AddCommGroup X] [MeasurableSpace X] [MeasurableAdd₂ X]
  {t : ℕ} (m : Measure X) [IsProbabilityMeasure m] (i : Torus t →+ X)
  {f : X → ℂ}

omit [MeasurableSpace X] [MeasurableAdd₂ X] in
private lemma delta_le (hb : ∀ x, ‖f x‖ ≤ 1) (u x : X) : ‖Gowers.delta u f x‖ ≤ 1 := by
  simp only [Gowers.delta,norm_mul,Complex.norm_conj]
  exact mul_le_one₀ (hb _) (norm_nonneg _) (hb _)

private lemma delta_meas (hf : Measurable f) (u : X) : Measurable (Gowers.delta u f) := by
  unfold Gowers.delta
  fun_prop

omit [MeasurableSpace X] [MeasurableAdd₂ X] in
private lemma delta_commute (f : X → ℂ) (y u x : X) :
    conj (Gowers.delta y (Gowers.delta u f) x) =
      Gowers.delta u (fun z => conj (Gowers.delta y f z)) x := by
  simp only [Gowers.delta,map_mul,Complex.conj_conj,add_right_comm x y u]
  ring

private lemma mixed_meas (hi : Measurable i) (hf : Measurable f) :
    Measurable (Function.uncurry (fun u v => orbitCorr m i (Gowers.delta u f) v)) := by
  have h : Measurable (fun p : (X × Torus t) × X =>
      conj (Gowers.delta (i p.1.2) (Gowers.delta p.1.1 f) p.2)) := by
    unfold Gowers.delta
    fun_prop
  exact (h.stronglyMeasurable.integral_prod_right' (ν := m)).measurable

variable [m.IsAddLeftInvariant]

lemma energy_corr (hi : Measurable i) (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1) :
    (↑(energy m i f) : ℂ) = ∫ v, orbitCorr m i f v ∂haar t := by
  rw [energy_eq_power,power_coeff m i hi hf hb,coeff_integral]
  simp [mFourier_zero]

theorem power_square_hasSum (hi : Measurable i) (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1) :
    HasSum (fun k => power m i f k ^ 2) (∫ v, ‖orbitCorr m i f v‖^2 ∂haar t) := by
  have hc : MemLp (orbitCorr m i f) 2 (haar t) :=
    MemLp.of_bound (orbitCorr_measurable m i hi hf).aestronglyMeasurable 1
      (Eventually.of_forall (orbitCorr_bound m i hb))
  have hp := torus_parseval hc
  simpa only [← power_coeff m i hi hf hb,Complex.norm_real,Real.norm_eq_abs,sq_abs] using hp

private lemma mean_delta (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1) :
    (∫ u, ∫ x, Gowers.delta u f x ∂m ∂m) = (↑(‖∫ x, f x ∂m‖^2) : ℂ) := by
  have hI : Integrable (Function.uncurry (fun u x => Gowers.delta u f x)) (m.prod m) := by
    apply Integrable.of_bound (show Measurable _ by
      unfold Function.uncurry Gowers.delta; fun_prop).aestronglyMeasurable 1
    exact Eventually.of_forall fun p => delta_le hb _ _
  rw [integral_integral_swap hI]
  simp only [Gowers.delta,integral_const_mul,integral_conj,integral_add_left_eq_self,
    integral_mul_const,Complex.mul_conj',Complex.ofReal_pow]

private lemma mixed_row (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1) (v : Torus t) :
    (∫ u, orbitCorr m i (Gowers.delta u f) v ∂m) = (↑(‖orbitCorr m i f v‖^2) : ℂ) := by
  simp only [orbitCorr,delta_commute]
  refine mean_delta m (f := fun x => conj (Gowers.delta (i v) f x))
    (Complex.continuous_conj.measurable.comp (delta_meas hf _)) ?_
  exact fun x => (Complex.norm_conj _).le.trans (delta_le hb _ _)

theorem square_identity (hi : Measurable i) (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1) :
    (∫ u, energy m i (Gowers.delta u f) ∂m) = ∑' k, power m i f k ^ 2 := by
  have hI : Integrable (Function.uncurry (fun u v => orbitCorr m i (Gowers.delta u f) v))
      (m.prod (haar t)) := by
    apply Integrable.of_bound (mixed_meas m i hi hf).aestronglyMeasurable 1
    exact Eventually.of_forall fun p => orbitCorr_bound m i (delta_le hb p.1) p.2
  have he (u : X) : (↑(energy m i (Gowers.delta u f)) : ℂ) =
      ∫ v, orbitCorr m i (Gowers.delta u f) v ∂haar t :=
    energy_corr m i hi (delta_meas hf u) (delta_le hb u)
  rw [(power_square_hasSum m i hi hf hb).tsum_eq]
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal,← integral_complex_ofReal]
  simp only [he]
  rw [integral_integral_swap hI]
  simp only [mixed_row m i hf hb]

#print axioms power_sum
#print axioms power_corr
#print axioms energy_corr
#print axioms power_square_hasSum
#print axioms square_identity
end Cyclic.Orders.Toral
