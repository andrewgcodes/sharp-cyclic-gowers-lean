import SharpShortThickAverage

/-! Orthogonality in the auxiliary torus converts the energy of the
horizontal average into a sum of squared label densities. -/
noncomputable section
namespace Cyclic.Sharp.Thick
open MeasureTheory UnitAddTorus Finset
open scoped Classical ENNReal ComplexConjugate
set_option autoImplicit false

variable {d s m n : ℕ} {M : Matrix (Fin m) (Fin d) ℤ} {D : Set (Ext M)}
    {S : Finset (Z m)} {ι : Torus s →+ Torus d}

lemma trig_sq (S : Finset (Z m)) (c : Z m → ℝ) :
    (∫ v, ‖trig S (fun l => (c l : ℂ)) v‖^2 ∂haar m) = ∑ l ∈ S, c l ^ 2 := by
  let f := trig S (fun l => (c l : ℂ))
  let F (l : Z m) (v : Torus m) := (c l : ℂ) * (mFourier (-l) v * f v)
  have hi (l : Z m) : Integrable (F l) (haar m) :=
    (continuous_const.mul ((mFourier (-l)).continuous.mul
      (trig_continuous S _))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he (v : Torus m) : (↑(‖f v‖^2) : ℂ) = ∑ l ∈ S, F l v := by
    rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,mul_comm]
    have hh : conj (f v) = ∑ l ∈ S, (c l : ℂ) * mFourier (-l) v := by
      simp only [f,trig,map_sum,map_mul,Complex.conj_ofReal,mFourier_neg]
    rw [hh,sum_mul]
    exact sum_congr rfl fun _ _ => mul_assoc _ _ _
  apply Complex.ofReal_injective
  change (↑(∫ v, ‖f v‖^2 ∂haar m) : ℂ) = _
  rw [← integral_complex_ofReal,Complex.ofReal_sum]
  simp_rw [he]
  rw [integral_finsetSum _ (fun l _ => hi l)]
  apply sum_congr rfl
  intro l hl
  have hh : (∫ v, mFourier (-l) v * f v ∂haar m) = (c l : ℂ) :=
    trig_coeff S (fun l => (c l : ℂ)) hl
  unfold F
  rw [integral_const_mul,hh,sq,Complex.ofReal_mul]

lemma averaged_sq_int (hD : MeasurableSet D) (hi : Measurable ι) (h : Supported D S)
    (hs : Size n D) :
    Integrable (fun x => ‖averaged D S ι x‖^2) (haar (d+m)) := by
  apply Integrable.of_bound ((averaged_measurable hD hi S).norm.pow_const 2).aestronglyMeasurable
    (((2:ℝ)^n)^2)
  filter_upwards with x
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (averaged_bound hD hi h hs x) 2

theorem averaged_energy (hD : MeasurableSet D) (hi : Measurable ι) (h : Supported D S)
    (hs : Size n D) :
    (∫ x, ‖averaged D S ι x‖^2 ∂haar (d+m)) =
      ∫ a, ∑ l ∈ S, weight D ι (Ext.mk M a l)^2 ∂haar d := by
  have ha := averaged_sq_int hD hi h hs
  have hj := (pair_preserving d m).integrable_comp_of_integrable ha
  unfold Function.comp at hj
  rw [integral_comp (pair_preserving d m) ha,integral_prod _ hj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
  simp only [averaged,fst_pair,snd_pair]
  exact trig_sq S (fun l => weight D ι (Ext.mk M a l))

lemma weight_sq_integrable (hD : MeasurableSet D) (hi : Measurable ι) (S : Finset (Z m)) :
    Integrable (fun a => ∑ l ∈ S, weight D ι (Ext.mk M a l)^2) (haar d) := by
  apply integrable_finsetSum
  intro l _
  apply Integrable.of_bound ((weight_int hD hi l).aestronglyMeasurable.pow 2) 1
  filter_upwards with a
  change ‖weight D ι (Ext.mk M a l) ^ 2‖ ≤ 1
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_one₀ (weight_nonneg _ _ _) (weight_le_one _ _ _)

lemma energy_heavy_le (hD : MeasurableSet D) (hi : Measurable ι) (h : Supported D S)
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (∫ a, ∑ l ∈ S, weight D ι (Ext.mk M a l)^2 ∂haar d) ≤
      ρ * (Ext.μ M).real D + (Ext.μ M).real (heavy D ι ρ) := by
  have hb := heavy_measurable hD hi ρ
  have hb' : Supported (heavy D ι ρ) S := fun x hx => h x hx.1
  rw [← sum_weights hD hi h,← sum_weights hb hi hb',← integral_const_mul,
    ← integral_add ((sum_weights_integrable hD hi S).const_mul _) (sum_weights_integrable hb hi S)]
  refine integral_mono (weight_sq_integrable hD hi S)
    (((sum_weights_integrable hD hi S).const_mul _).add (sum_weights_integrable hb hi S)) ?_
  intro a
  dsimp only
  rw [mul_sum,← sum_add_distrib]
  exact sum_le_sum fun l _ => weight_sq_le hD hi hρ _

theorem mass_heavy_le (hD : MeasurableSet D) (hi : Measurable ι) (h : Supported D S)
    (hs : Size n D) (W : Finset (Z (d+m)))
    (hk : ∀ w ∈ W.image (fst d m), ∀ t, mFourier w (ι t) = 1) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    mass (mFourierCoeff (signal D S)) W ≤
      ρ * (2:ℝ)^n + (Ext.μ M).real (heavy D ι ρ) := by
  refine (averaged_mass hD hi h hs W hk).trans ?_
  rw [averaged_energy hD hi h hs]
  exact (energy_heavy_le hD hi h hρ).trans
    (add_le_add (mul_le_mul_of_nonneg_left (measure_bound hD h hs) hρ) le_rfl)

#print axioms trig_sq
#print axioms averaged_energy
#print axioms mass_heavy_le
end Cyclic.Sharp.Thick
end
